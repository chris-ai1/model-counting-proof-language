// Runs Arjun as Ganak does for an unweighted count without projection, and prints the formula after its two parts:
//   input V .. (these variables define all others), stage NAME, map VAR LIT (what variable VAR of the input is now), mult N, p cnf .., clauses
// Usage: arjun_stages F.cnf [SBVA steps in K, default 1000]
#include <arjun/arjun.h>
#include <fstream>
#include <iostream>
#include <memory>
#include <sstream>
using namespace ArjunNS;
using CMSat::Lit;

static void show(const char* name, const SimplifiedCNF& cnf) {
    std::cout << "stage " << name << "\n";
    for (const auto& [v, l] : cnf.get_orig_to_new_var()) std::cout << "map " << v + 1 << " " << l << "\n";
    std::cout << "mult " << *cnf.get_multiplier_weight() << "\np cnf " << cnf.nVars() << " " << cnf.get_clauses().size() << "\n";
    for (const auto& c : cnf.get_clauses()) {
        for (const auto& l : c) std::cout << l << " ";
        std::cout << "0\n";
    }
}

int main(int argc, char** argv) {
    std::unique_ptr<CMSat::FieldGen> fg = std::make_unique<FGenMpz>();
    SimplifiedCNF cnf(fg);
    std::ifstream in(argv[1]);
    std::string line;
    std::vector<Lit> cl;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == 'c') continue;
        std::istringstream s(line);
        if (line[0] == 'p') {
            std::string a;
            uint32_t n;
            s >> a >> a >> n;
            cnf.new_vars(n);
            continue;
        }
        for (int l; s >> l;) {
            if (l) cl.emplace_back(std::abs(l) - 1, l < 0);
            else { cnf.add_clause(cl); cl.clear(); }
        }
    }
    std::vector<uint32_t> all(cnf.nVars());
    for (uint32_t v = 0; v < all.size(); v++) all[v] = v;
    cnf.set_sampl_vars(all);

    Arjun arjun;
    arjun.set_verb(0);
    arjun.set_or_gate_based(1);
    arjun.set_xor_gates_based(1);
    arjun.set_ite_gate_based(1);
    arjun.set_irreg_gate_based(1);
    const auto info = arjun.standalone_minimize_indep_info(cnf, Arjun::InterpConf(), false);
    std::cout << "input";
    for (const auto& v : info.free_vars) std::cout << " " << v + 1;
    for (const auto& v : cnf.get_sampl_vars()) std::cout << " " << v + 1;
    std::cout << "\n";
    Arjun::ElimToFileConf conf;
    conf.num_sbva_steps = 0;
    conf.do_extend_indep = false;   // it only says more about the variables
    conf.do_renumber = false;
    arjun.standalone_elim_to_file(cnf, conf, SimpConf(), Arjun::InterpConf());
    show("simplified", cnf);
    const int steps = argc > 2 ? atoi(argv[2]) : 1000;
    if (steps) arjun.standalone_sbva(cnf, steps, conf.sbva_cls_cutoff, conf.sbva_lits_cutoff, conf.sbva_tiebreak, conf.sbva_max_new_vars);
    show("sbva", cnf);
}
