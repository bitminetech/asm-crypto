import Proofs.BlsG2Uncompress.RISCVRootReject
import Proofs.BlsG2Uncompress.RISCVInfinityStores
import Proofs.BlsG2Uncompress.RISCVOutputReplay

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


open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy copyLoop)
open Crypto.AES128CTR.RISCV64 (runDecoded run_keeps_register)
open Crypto.RISCV64 (Reg)
open Crypto.BlsG1Uncompress.RISCV64 (zeroLoop zeroCycle)
open EthLib.Base.ByteOrder (toLE)

structure ZAccess (base : Addr) (s : CPU) : Prop where
  one : OnePermissions .finiteZ base s
  zero : ZeroPermissions .finiteZ s
  frozen : ∀ i < 48, let p := s.mem.perm (base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 i)
    (p.w && !p.x) = false
  literal : (readWords s.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes =
    toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus)

def zOne (s : CPU) := storeOneState .finiteZ s
def zStored (s : CPU) := storeZeroState .finiteZ (zOne s)

theorem ZAccess.advance (grant : ZAccess base s) (stable : Stable s t) (stack : t.reg 2#5 = s.reg 2#5) :
    ZAccess base t := by
  have eq : OneSite.finiteZ.destination t = OneSite.finiteZ.destination s := by
    simp only [OneSite.destination, stack]
  refine ⟨⟨grant.one.sourceValid, by rw [eq]; exact grant.one.destValid,
    by rw [eq]; exact grant.one.separate, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun n hn => stable.keeps_access _ (grant.one.readable n hn)
  · intro n hn
    rw [eq]
    exact stable.keeps_access _ (grant.one.writable n hn)
  · intro n hn
    apply stable.keeps_access
    simpa only [ZeroSite.dest, stack] using grant.zero n hn
  · intro i hi
    rw [stable.permissions]
    exact grant.frozen i hi
  · have same : readWords t.mem (base + BitVec.ofNat 64 riscvOneDelta) =
        readWords s.mem (base + BitVec.ofNat 64 riscvOneDelta) := stable.readonly_limbs _ grant.frozen
    rw [same, grant.literal]

theorem copy_register (s : CPU) (n : Nat) (r : Reg) (kept : r ∈ ([9#5, 18#5, 19#5] : List Reg)) :
    (runCopy s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runCopy]
    apply Eq.trans _ ih
    apply run_keeps_register
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kept
    rcases kept with rfl | rfl | rfl <;> decide +kernel

theorem one_register (s : CPU) (r : Reg) (kept : r ∈ ([9#5, 18#5, 19#5] : List Reg)) :
    (zOne s).reg r = s.reg r := by
  unfold zOne storeOneState
  rw [copy_register _ _ _ kept]
  change (runDecoded OneSite.finiteZ.setup s).reg r = _
  apply run_keeps_register
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kept
  rcases kept with rfl | rfl | rfl <;> decide +kernel

theorem zero_register (s : CPU) (r : Reg) (kept : r ∈ ([9#5, 18#5, 19#5] : List Reg)) :
    (storeZeroState .finiteZ s).reg r = s.reg r := by
  have loop (u : CPU) (n : Nat) : (zeroLoop u n).reg r = u.reg r := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply Eq.trans _ ih
      change (runDecoded zeroCycle (zeroLoop u n)).reg r = _
      apply run_keeps_register
      simp only [List.mem_cons, List.not_mem_nil, or_false] at kept
      rcases kept with rfl | rfl | rfl <;> decide +kernel
  unfold storeZeroState
  rw [loop]
  change (runDecoded (zeroSetup .finiteZ) s).reg r = _
  apply run_keeps_register
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kept
  rcases kept with rfl | rfl | rfl <;> decide +kernel

theorem ZAccess.one_exit (grant : ZAccess base s) (pc : s.pc = base + 0x186#64) :
    (zOne s).pc = base + 0x1aa#64 ∧ Anchored s (zOne s) := by
  have done := one_store_exit .finiteZ base s pc grant.one.sourceValid grant.one.destValid grant.one.separate
  exact ⟨done.1, done.2.1, one_register _ _ (by decide), done.2.2, one_register _ _ (by decide)⟩

theorem ZAccess.exit (grant : ZAccess base s) (pc : s.pc = base + 0x186#64) :
    (zStored s).pc = base + 0x1bc#64 ∧ Anchored s (zStored s) := by
  obtain ⟨next, anchors⟩ := grant.one_exit pc
  have done := zero_store_exit .finiteZ base (zOne s) next
  exact ⟨done.1, anchors.trans ⟨done.2, zero_register _ _ (by decide),
    zero_register _ _ (by decide), zero_register _ _ (by decide)⟩⟩

#print axioms ZAccess.advance
#print axioms copy_register
#print axioms one_register
#print axioms zero_register
#print axioms ZAccess.one_exit
#print axioms ZAccess.exit

end Crypto.BlsG2Uncompress.RISCV64
