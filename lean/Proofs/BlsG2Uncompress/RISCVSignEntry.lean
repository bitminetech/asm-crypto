import Proofs.BlsG2Uncompress.RISCVSignAdmission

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


open Crypto.BlsFp2SignBit.RISCV64.StandardCall (AmbientInvocation)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.Baseline (Region)

variable {x : Element} {y : Nat × Nat}

def signEntry (base : Addr) (s : CPU) := entered .sign base s
def signPC (base : Addr) := base + BitVec.ofInt 64 riscvSignBitDelta
def SignRoom (base : Addr) (s : CPU) := SignPlacement (signPC base) (signEntry base s)

theorem sign_arguments (base : Addr) (s : CPU) :
    (signEntry base s).reg 2#5 = s.reg 2#5 ∧
    (signEntry base s).reg 10#5 = s.reg 2#5 + 96#64 ∧
    (signEntry base s).reg 11#5 = s.reg 2#5 + 384#64 ∧
    (signEntry base s).reg 1#5 = base + 0x186#64 ∧
    (signEntry base s).mem = s.mem :=
  let f := entered_effect .sign base s
  ⟨f.stack, f.first, f.second, f.resume, f.memory⟩

theorem AfterRoot.sign_resources (h : AfterRoot base s a x) (room : SignRoom base s)
    (ok : rootChoice x = some y) :
    ∃ c : AmbientInvocation (signPC base), c.cpu = signEntry base a := by
  obtain ⟨sp, src, dst, link, mem⟩ := sign_arguments base a
  obtain ⟨sp0, src0, dst0, link0, mem0⟩ := sign_arguments base s
  have valid : (readFp2 (signEntry base a).mem ((signEntry base a).reg 10#5)).canonical := by
    rw [src, mem, h.anchors.stack]
    exact coeffs_valid (h.root y ok) (ARM64.packed_root_valid (a := rhs x) ok)
  exact room.resources (h.stable.memory mem0 mem) (entered_effect .sign base a).pc
    (sp.trans (h.anchors.stack.trans sp0.symm)) (link.trans link0.symm)
    (src.trans ((congrArg (· + 96#64) h.anchors.stack).trans src0.symm))
    (dst.trans ((congrArg (· + 384#64) h.anchors.stack).trans dst0.symm)) valid

theorem FrameLimits.plus (limits : FrameLimits s) (off : Nat) (fits : off < 400) :
    (s.reg 2#5 + BitVec.ofNat 64 off).toNat = (s.reg 2#5).toNat + off := by
  have room := limits.above
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem FrameLimits.read (limits : FrameLimits s) (off : Nat) (fits : off + 96 ≤ 400)
    (same : ∀ p, (s.reg 2#5).toNat + off ≤ p.toNat → p.toNat < (s.reg 2#5).toNat + off + 96 →
      a.mem.cells p = b.mem.cells p) :
    readFp2 a.mem (s.reg 2#5 + BitVec.ofNat 64 off) = readFp2 b.mem (s.reg 2#5 + BitVec.ofNat 64 off) := by
  have room := limits.above
  have pos := limits.plus off (by omega)
  apply fp2_bytes_agree
  · change (s.reg 2#5 + BitVec.ofNat 64 off).toNat + 96 ≤ 2^64
    omega
  · intro p hit
    change (s.reg 2#5 + BitVec.ofNat 64 off).toNat ≤ p.toNat ∧
      p.toNat < (s.reg 2#5 + BitVec.ofNat 64 off).toNat + 96 at hit
    rw [pos] at hit
    exact same p hit.1 hit.2

#print axioms sign_arguments
#print axioms AfterRoot.sign_resources
#print axioms FrameLimits.plus
#print axioms FrameLimits.read

end Crypto.BlsG2Uncompress.RISCV64
