import Proofs.AES128CTR.ARM64Registers

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.AES128CTR.ARM64

def keepX18 (r : Nat) : Bool := r == 18

abbrev PlatformFrame := RegisterFrame keepX18

theorem platform_x18 {s t : State} (held : PlatformFrame s t) :
    t.readReg64 .x18 = s.readReg64 .x18 := held.regs 18#5 (by decide)

theorem platform_of_x18 {s t : State} (reg : t.readReg64 .x18 = s.readReg64 .x18)
    (vec : t.vregs = s.vregs) (fp : t.fpsr = s.fpsr) (thread : t.tpidrEl0 = s.tpidrEl0) :
    PlatformFrame s t := by
  refine ⟨?_,vec,fp,thread⟩
  intro i kept
  have at18 : i = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp kept)
  subst i
  exact reg

end Crypto.BlsPsi2.ARM64
