import Proofs.BlsG2Uncompress.RISCVRootAdmission
import Proofs.BlsG2Uncompress.RISCVRootCall

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp2Sqrt.RISCV64
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.Baseline (Region)

variable {x : Element}

def rootEntry (base : Addr) (s : CPU) := entered .sqrt base s
def rootPC (base : Addr) := base + BitVec.ofInt 64 riscvSqrtDelta
def RootRoom (base : Addr) (s : CPU) := RootPlacement (rootPC base) (rootEntry base s)

theorem root_arguments (base : Addr) (s : CPU) :
    (rootEntry base s).reg 2#5 = s.reg 2#5 ∧
    (rootEntry base s).reg 10#5 = s.reg 2#5 + 192#64 ∧
    (rootEntry base s).reg 11#5 = s.reg 2#5 + 96#64 ∧
    (rootEntry base s).reg 1#5 = base + 0x17c#64 ∧
    (rootEntry base s).mem = s.mem :=
  let f := entered_effect .sqrt base s
  ⟨f.stack, f.first, f.second, f.resume, f.memory⟩

theorem RootInput.argument (h : RootInput base s a x) :
    (readFp2 (rootEntry base a).mem ((rootEntry base a).reg 10#5)).bytes = rhs x := by
  obtain ⟨_, src, _, _, mem⟩ := root_arguments base a
  rw [src, mem, h.anchors.stack]
  exact h.radicand

theorem RootInput.resources (h : RootInput base s a x) (room : RootRoom base s) :
    ∃ c : Resources (rootPC base), c.cpu = rootEntry base a := by
  obtain ⟨sp, src, dst, link, mem⟩ := root_arguments base a
  obtain ⟨sp0, src0, dst0, link0, mem0⟩ := root_arguments base s
  unfold RootRoom at room
  exact room.resources (h.stable.memory mem0 mem) (entered_effect .sqrt base a).pc
    (sp.trans (h.anchors.stack.trans sp0.symm)) (link.trans link0.symm)
    (src.trans ((congrArg (· + 192#64) h.anchors.stack).trans src0.symm))
    (dst.trans ((congrArg (· + 96#64) h.anchors.stack).trans dst0.symm))
    (coeffs_valid h.argument (ARM64.rhs_valid x))

theorem RootCall.keeps_x (call : RootCall (rootPC base) (rootEntry base a) events t)
    (h : RootInput base s a x) (room : RootRoom base s) (space : FiniteParserPlacement base s) :
    (readFp2 t.mem (s.reg 2#5)).bytes = x := by
  obtain ⟨sp, _, dst, _, mem⟩ := root_arguments base a
  have enough : 1424 ≤ (s.reg 2#5).toNat := (root_arguments base s).1 ▸
    (show 1424 ≤ ((rootEntry base s).reg 2#5).toNat from room.stackAvailable)
  have below := Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 1424 enough
  have upper := space.upper
  have above : (s.reg 2#5 + 96#64).toNat = (s.reg 2#5).toNat + 96 := by
    rw [BitVec.toNat_add, show (96#64).toNat = 96 from rfl, Nat.mod_eq_of_lt (by omega)]
  have same : readFp2 t.mem (s.reg 2#5) = readFp2 (rootEntry base a).mem (s.reg 2#5) := by
    apply fp2_bytes_agree
    · change (s.reg 2#5).toNat + 96 ≤ 2^64
      omega
    · intro p hit
      change (s.reg 2#5).toNat ≤ p.toNat ∧ p.toNat < (s.reg 2#5).toNat + 96 at hit
      apply call.outside
      rintro (spill | out)
      · change ((rootEntry base a).reg 2#5 - BitVec.ofNat 64 1424).toNat ≤ p.toNat ∧
          p.toNat < ((rootEntry base a).reg 2#5 - BitVec.ofNat 64 1424).toNat + 1424 at spill
        rw [sp, h.anchors.stack, below] at spill
        omega
      · change ((rootEntry base a).reg 11#5).toNat ≤ p.toNat ∧
          p.toNat < ((rootEntry base a).reg 11#5).toNat + 96 at out
        rw [dst, h.anchors.stack, above] at out
        omega
  rw [same, mem]
  exact h.value

#print axioms root_arguments
#print axioms RootInput.argument
#print axioms RootInput.resources
#print axioms RootCall.keeps_x

end Crypto.BlsG2Uncompress.RISCV64
