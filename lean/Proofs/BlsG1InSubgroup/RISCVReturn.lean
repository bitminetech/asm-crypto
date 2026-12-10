import Proofs.BlsG1InSubgroup.RISCVEntryFrame

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlots)
open Crypto.HMACSHA256.ARM64 (writeWords_perm writeWords_canRead writeWords_outside read64_eq_of_cells)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.BlsG1Double.RISCV64 (ReadWindow)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

theorem retire_result_and_release {base : Addr} {initial s actual : CPU}
    {env : MemorySchedule (scopeAt base initial).protected} {tick : Nat} {machine : Machine}
    {pInf goodX zeroY : Bool}
    (pc : s.pc = base + 304#64) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (incoming : BorrowAgreement (scopeAt base initial).protected s actual)
    (destination : s.reg 18#5 = initial.reg 11#5) (valid : (resultRegion initial).Valid)
    (write : (Access.write (s.reg 18#5) .double).permitted s.mem = true)
    (p : s.reg 19#5 = boolWord pInf) (x : s.reg 20#5 = boolWord goodX)
    (y : (s.reg 5#5 = 0#64) ↔ zeroY = true)
    (stack : s.reg 2#5 = initial.reg 2#5 - 448#64) (stackValid : (fullStack initial).Valid)
    (stackApart : (fullStack initial).Disjoint (resultRegion initial))
    (codeValid : (wrapperRegion base).Valid) (codeApart : (wrapperRegion base).Disjoint (resultRegion initial))
    (read : ReadWindow (fullStack initial) s.mem) (saved : SavedImage initial s)
    (link : (initial.reg 1#5).toNat % 2 = 0)
    (permission : ScopedPermissions (scopeAt base initial) s.mem)
    (ram : ∀ p, (scopeAt base initial).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    let afterStore := runDecoded (wrapperSpan 107 5) s
    let events := observations (wrapperSpan 107 5) s ++ observations (wrapperSpan 112 15) afterStore
    ∃ final out, MixedRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      out.reg 10#5 = 0#64 ∧ out.reg 2#5 = initial.reg 2#5 ∧ out.pc = initial.reg 1#5 ∧
      out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5 ∧
      (∀ slot ∈ frameSlots, out.reg slot.register = initial.reg slot.register) ∧
      out.mem.read64 (initial.reg 11#5) = boolWord (pInf || (goodX && zeroY)) ∧
      (∀ a, (scopeAt base initial).protected a → ¬(resultRegion initial).Contains a →
        out.mem.cells a = s.mem.cells a) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base initial) (memoryEvent a) := by
  let afterStore := runDecoded (wrapperSpan 107 5) s
  obtain ⟨middle,live,first,current,hardware,agreed,_,_,_,answer,frame,rights⟩ :=
    retire_result (tick := tick) pc align entry placed incoming destination valid write p x y permission ram board view
  have effect : ResultEffect s afterStore (pInf || (goodX && zeroY)) := result_effect s pInf goodX zeroY p x y
  have written : afterStore.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (initial.reg 11#5)
      (fun _ => boolWord (pInf || (goodX && zeroY))) 1 := by
    rw [effect.memory,show s.reg 18 = initial.reg 11#5 from destination]
    simp [Crypto.HMACSHA256.ARM64.writeWords]
  have nativeFrame (a : Addr) (apart : ¬(resultRegion initial).Contains a) :
      afterStore.mem.cells a = s.mem.cells a := by
    rw [written]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ valid _ apart)
  have resultPC : afterStore.pc = base + 322#64 := by
    rw [effect.pc,pc,BitVec.add_assoc]
    rfl
  have resultRead : ReadWindow (fullStack initial) afterStore.mem := by
    intro i aligned fits
    have grant := read i aligned fits
    simp only [Access.permitted, Bool.and_eq_true] at grant ⊢
    exact ⟨grant.1, written.symm ▸ writeWords_canRead _ _ _ _ _ _ grant.2⟩
  have resultSaved : SavedImage initial afterStore := by
    apply saved.preserved stackValid
    intro a inside
    apply nativeFrame
    intro contained
    rw [saved_slice] at inside
    exact stackApart a ⟨slice_inside _ _ _ stackValid (by simp [fullStack]) (by decide) a inside,contained⟩
  have resultPermissions : ScopedPermissions (scopeAt base initial) afterStore.mem := permission.preserved (fun a => by rw [written,writeWords_perm])
  have nativeCode := code_after_child entry (fun j hj =>
    nativeFrame _ (fun inResult => codeApart _ ⟨caller_region_contains_offset _ codeValid j hj,inResult⟩))
  have liveCode := code_after_child placed (fun j hj => by
    have inCode := caller_region_contains_offset _ codeValid j hj
    have held : (scopeAt base initial).protected (base + BitVec.ofNat 64 j) :=
      .inl (.inr (.inr (.inr (.inr (.inl inCode)))))
    exact (frame _ held (fun inResult => codeApart _ ⟨inCode,inResult⟩)).trans (incoming.memory _ held))
  obtain ⟨final,out,last,done,stable,sp,ret,status,gp,tp,registers,memory,access⟩ :=
    retire_release (tick := tick + (observations (wrapperSpan 107 5) s).length)
      resultPC align nativeCode liveCode agreed (effect.stack.trans stack) resultRead link resultSaved
      resultPermissions ram (board.of_system hardware) current
  have answerAgreement : out.mem.read64 (initial.reg 11#5) = live.mem.read64 (initial.reg 11#5) := by
    apply read64_eq_of_cells
    intro j
    have held : (scopeAt base initial).protected ((resultRegion initial).base + BitVec.ofNat 64 j) :=
      .inr (.inr (caller_region_contains_offset _ valid j.val j.isLt))
    exact (memory _ held).trans (agreed.memory _ held)
  have keep (r : Crypto.RISCV64.Reg) (held : r ∈ ([3#5,4#5] : List Crypto.RISCV64.Reg)) :
      afterStore.reg r = s.reg r :=
    keeps_regs (by decide +kernel) s r held
  exact ⟨final,out,MixedRun.aes first (by simpa only [List.append_nil] using MixedRun.aes last (MixedRun.nil _ _ _)),
    done,hardware.trans stable,status.trans effect.status,sp,ret,(gp.trans (keep _ (by decide))),(tp.trans (keep _ (by decide))),
    registers,answerAgreement.trans answer,
    fun a held away => (memory a held).trans (nativeFrame a away),
    fun e member a inEvent => (List.mem_append.mp member).elim (fun h => rights e h a inEvent) (fun h => access e h a inEvent)⟩

#print axioms retire_result_and_release

end Crypto.BlsG1InSubgroup.RISCV64
