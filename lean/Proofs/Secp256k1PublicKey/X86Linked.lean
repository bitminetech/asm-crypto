import Proofs.Secp256k1PublicKey.Code
import Proofs.Secp256k1PointMul.X86Linked
import Proofs.Secp256k1PointAffine.X86Linked

namespace Crypto.Secp256k1.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (platformState MemoryEffect ObservedByte ReadsAgree)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X25519.Invert.X86_64 (LinkedForm linked_platform)
open Crypto.Poly1305.X86_64 (localAccesses localAccesses_overlay)

def mulBase (base : Val) := base + BitVec.ofNat 64 PublicKeyImage.X86_64.mulTarget
def affineBase (base : Val) := base + BitVec.ofNat 64 PublicKeyImage.X86_64.affineTarget

inductive Image where
  | main
  | multiply (child : PointMul.X86_64.Image)
  | affine (child : PointAffine.X86_64.Image)

def observes (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .setcc _ (.reg _ false) => some []
  | .bin .test .b (.reg _ false) (.reg _ false) => some []
  | _ => localAccesses s i

private theorem observes_overlay (s : Cpu) (m : Mem) (i : Instr) :
    observes {s with mem := m} i = observes s i := by
  unfold observes
  split <;> first | rfl | exact localAccesses_overlay s m i

inductive ParentForm : Instr → Prop
  | ordinary {i : Instr} (known : LinkedForm i) (noSet : ∀ cc r, i.op ≠ .setcc cc (.reg r))
      (noTest : ∀ l r, i.op ≠ .bin .test .b (.reg l) (.reg r)) : ParentForm i
  | setByte (cc : Cc) (r : GPR) (n : Nat) : ParentForm ⟨.setcc cc (.reg r), n⟩
  | testByte (l r : GPR) (n : Nat) : ParentForm ⟨.bin .test .b (.reg l) (.reg r), n⟩
  | swapQuad (r : GPR) (n : Nat) : ParentForm ⟨.bswap .q r, n⟩

theorem swap_quad_effect (s : Cpu) (r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bswap .q r, n⟩ s =
      {s with regs := s.regs.set r (Value.bswap .q (s.regs.get r)), rip := s.rip + BitVec.ofNat 64 n} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg]

private theorem ordinary_observes {s : Cpu} {i : Instr}
    (noSet : ∀ cc r, i.op ≠ .setcc cc (.reg r))
    (noTest : ∀ l r, i.op ≠ .bin .test .b (.reg l) (.reg r)) :
    observes s i = localAccesses s i := by
  unfold observes
  split
  · rename_i cc r eq
    exact (noSet cc r eq).elim
  · rename_i l r eq
    exact (noTest l r eq).elim
  · rfl

private theorem effect {i : Instr} (form : ParentForm i) (s : Cpu) (m : Mem) (data : List DataAccess)
    (live : s.ms = none) (seen : observes s i = some data) (reads : ReadsAgree data s.mem m) :
    ∃ e : MemoryEffect, (∀ p, e.touches p → ObservedByte data true p) ∧
      (step i s).mem = e.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := e.apply m} := by
  cases form with
  | ordinary known noSet noTest =>
    exact known.memory_effect s m data live ((ordinary_observes noSet noTest).symm.trans seen) reads
  | setByte cc r n =>
    rw [step_setcc_reg cc r live, step_setcc_reg cc r (by exact live)]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩
  | testByte l r n =>
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, MemoryEffect.apply]
  | swapQuad r n =>
    have otherLive : ({s with mem := m} : Cpu).ms = none := live
    rw [swap_quad_effect s r n live, swap_quad_effect _ r n otherLive]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩

private theorem platform {i : Instr} (form : ParentForm i) (s : Cpu) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases form with
  | ordinary known => exact linked_platform known s live
  | setByte cc r n => rw [step_setcc_reg cc r live]; rfl
  | testByte l r n =>
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, platformState, Flags.logic, Flags.fromResult]
  | swapQuad r n => rw [swap_quad_effect s r n live]; rfl

def family (base : Val) : Family Image where
  bytes
    | .main => PublicKeyImage.X86_64.instructions
    | .multiply child => (PointMul.X86_64.family (mulBase base)).bytes child
    | .affine child => (PointAffine.X86_64.family (affineBase base)).bytes child
  address
    | .main => base
    | .multiply child => (PointMul.X86_64.family (mulBase base)).address child
    | .affine child => (PointAffine.X86_64.family (affineBase base)).address child
  decoder
    | .main => decodeChunk
    | .multiply child => (PointMul.X86_64.family (mulBase base)).decoder child
    | .affine child => (PointAffine.X86_64.family (affineBase base)).decoder child
  form
    | .main => ParentForm
    | .multiply child => (PointMul.X86_64.family (mulBase base)).form child
    | .affine child => (PointAffine.X86_64.family (affineBase base)).form child
  observes
    | .main => observes
    | .multiply child => (PointMul.X86_64.family (mulBase base)).observes child
    | .affine child => (PointAffine.X86_64.family (affineBase base)).observes child
  observes_overlay := by
    intro r s mem op
    cases r with
    | main => exact observes_overlay s mem op
    | multiply child => exact (PointMul.X86_64.family (mulBase base)).observes_overlay child s mem op
    | affine child => exact (PointAffine.X86_64.family (affineBase base)).observes_overlay child s mem op
  memory_effect := by
    intro r op form s other data live seen reads
    cases r with
    | main => exact effect form s other data live seen reads
    | multiply => exact (PointMul.X86_64.family (mulBase base)).memory_effect form s other data live seen reads
    | affine => exact (PointAffine.X86_64.family (affineBase base)).memory_effect form s other data live seen reads
  platform := by
    intro r op form s live
    cases r with
    | main => exact platform form s live
    | multiply => exact (PointMul.X86_64.family (mulBase base)).platform form s live
    | affine => exact (PointAffine.X86_64.family (affineBase base)).platform form s live

theorem embed_mul {base : Val} {a : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (PointMul.X86_64.family (mulBase base)) a s events t) :
    LinkedReplay (family base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op data tail live fetched form seen grants step ih =>
    exact LinkedReplay.step (family := family base) (r := .multiply image) live fetched form seen grants ih

theorem embed_affine {base : Val} {a : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (PointAffine.X86_64.family (affineBase base)) a s events t) :
    LinkedReplay (family base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op data tail live fetched form seen grants step ih =>
    exact LinkedReplay.step (family := family base) (r := .affine image) live fetched form seen grants ih

end Crypto.Secp256k1.PublicKey.X86_64
