import Mereology.ClassStructure
import Mereology.OpenQuotation

namespace Mereology
namespace SchemaTemplates

universe u
variable {D : Type u}

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def three (a b c : A) : Fin 3 → A := extend a (extend b (extend c Fin.elim0))
def four (a b c d : A) : Fin 4 → A := extend a (extend b (extend c (extend d Fin.elim0)))
def six (a b c d e f : A) : Fin 6 → A :=
  extend a (extend b (extend c (extend d (extend e (extend f Fin.elim0)))))

def graphName (M : LanguageStructure D) (d : D) :
    Defined M 4 (fun v => M.GraphName d (v 0) (v 1) (v 2) (v 3)) := by open_formula

def graph (M : LanguageStructure D) (d : D) :
    Defined M 3 (fun v => M.Graph d (v 0) (v 1) (v 2)) := by open_formula

def edge (M : LanguageStructure D) :
    Defined M 3 (fun v => M.Edge (v 0) (v 1) (v 2)) := by open_formula

def atomCode (M : LanguageStructure D) :
    Defined M 6 (fun v => M.AtomCode (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by open_formula

end SchemaTemplates
end Mereology
