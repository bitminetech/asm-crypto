import Proofs.X25519Invert.ARM64Loop

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported (canRead_write64 canWrite_write64)
open Crypto.X25519.Add.ARM64 (storeWords)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.X25519.Mul.ARM64 (SerialResult StackRead StackWrite scratch stackImage)

structure StackGrants (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  source : ∀ i : Fin 4, s.mem.canRead (s.sp + BitVec.ofNat 64 (i.val * 8)) 8 = true
  accumulator : ∀ i : Fin 4, s.mem.canRead (s.sp + 32#64 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  output : ∀ i : Fin 4, s.mem.canWrite (s.sp + 32#64 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  scratchRead : StackRead s.mem (s.sp - 64#64)
  scratchWrite : StackWrite s.mem (s.sp - 64#64)

theorem CallSite.callee_resources (site : CallSite) (s : Arm64.State) (grants : StackGrants s) :
    MultiplyResources (site.callee s) := by
  obtain ⟨output, left, right, _, stack, memory, _⟩ := site.prepare_effect s
  have mem : (site.callee s).mem = s.mem := (site.memory _).trans memory
  have sp : (site.callee s).sp = s.sp := (site.enter_stack _).trans stack
  have arg0 : (site.callee s).readReg64 .x0 = s.sp + 32#64 :=
    (site.enter_keeps _ (by decide : (0#5 : BitVec 5) ≠ 30#5)).trans output
  have arg1 : (site.callee s).readReg64 .x1 = s.sp + 32#64 :=
    (site.enter_keeps _ (by decide : (1#5 : BitVec 5) ≠ 30#5)).trans left
  have arg2 : (site.callee s).readReg64 .x2 = s.sp + site.rightOffset.zeroExtend 64 :=
    (site.enter_keeps _ (by decide : (2#5 : BitVec 5) ≠ 30#5)).trans right
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [mem, arg1]
    exact grants.accumulator i
  · intro i
    rw [mem, arg2]
    cases site
    · exact grants.accumulator i
    · change s.mem.canRead (s.sp + 0#64 + BitVec.ofNat 64 (i.val * 8)) 8 = true
      rw [BitVec.add_zero]
      exact grants.source i
  · intro i
    rw [mem, arg0]
    exact grants.output i
  · unfold Arm64.State.spAligned
    rw [sp]
    exact grants.aligned
  · rw [scratch, mem, sp]
    exact ⟨grants.scratchRead, grants.scratchWrite⟩

private theorem product_memory_grants (s out : Arm64.State) (effect : SerialResult s out) :
    (∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true) ∧
      (∀ p n, out.mem.canWrite p n = s.mem.canWrite p n) := by
  rw [effect.memory]
  constructor
  · intro p n readable
    unfold storeWords
    iterate 4 apply canRead_write64
    exact writeWords_canRead _ _ _ _ _ _ readable
  · intro p n
    simp [storeWords, stackImage]

theorem CallSite.keeps_grants (site : CallSite) (s out : Arm64.State)
    (effect : SerialResult (site.callee s) out) (grants : StackGrants s) : StackGrants out := by
  have mem : (site.callee s).mem = s.mem := (site.memory _).trans (site.prepare_effect s).2.2.2.2.2.1
  have sp : out.sp = s.sp := effect.stack.trans ((site.enter_stack _).trans (site.prepare_effect s).2.2.2.2.1)
  obtain ⟨readable, writable⟩ := product_memory_grants _ _ effect
  rw [mem] at readable writable
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Arm64.State.spAligned
    rw [sp]
    exact grants.aligned
  · intro i
    rw [sp]
    exact readable _ _ (grants.source i)
  · intro i
    rw [sp]
    exact readable _ _ (grants.accumulator i)
  · intro i
    rw [sp, writable]
    exact grants.output i
  · intro i
    rw [sp]
    exact readable _ _ (grants.scratchRead i)
  · intro i
    rw [sp, writable]
    exact grants.scratchWrite i

end Crypto.X25519.Invert.ARM64
