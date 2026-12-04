import Proofs.KzgFrFromDigest.X86Fragments
import Proofs.KzgFrFromDigest.X86Return

namespace Crypto.Kzg.FrFromDigest.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (q_trunc saveEvents restoreEvents)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event dataAccesses)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect execute_append)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister returnSlots returnCode restoreSlot
  popInstruction pop_step releaseFrame release_step lea_stack)

def observe : List Instr → Cpu → Option (List Event)
  | [], _ => some []
  | i :: tail, s => do
    let data ← localAccesses s i
    let rest ← observe tail (step i s)
    pure ((s.rip, i, data) :: rest)

theorem observe_append (a b : List Instr) (s : Cpu) :
    observe (a ++ b) s = (do
      let x ← observe a s
      let y ← observe b (execute a s)
      pure (x ++ y)) := by
  induction a generalizing s with
  | nil =>
    simp only [List.nil_append, observe.eq_1, execute, List.foldl_nil]
    cases h : observe b s <;> rfl
  | cons i tail ih =>
    simp only [List.cons_append, observe.eq_2, ih]
    change _ = (do
      let x ← (do let d ← localAccesses s i; let e ← observe tail (step i s); pure ((s.rip, i, d) :: e))
      let y ← observe b (execute tail (step i s))
      pure (x ++ y))
    cases localAccesses s i <;> cases observe tail (step i s) <;>
      cases observe b (execute tail (step i s)) <;> rfl

theorem grants_of_observes {rights : Authority} {s : Cpu} {ops : List Instr} {events : List Event}
    (trace : observe ops s = some events)
    (allowed : ∀ event ∈ events, ∀ a ∈ event.2.2, ∀ p, DataByte a p →
      canonical p = true ∧ (if a.write then rights.writable p else rights.readable p)) :
    DataGrants rights ops s := by
  induction ops generalizing s events with
  | nil => trivial
  | cons i tail ih =>
    cases found : localAccesses s i with
    | none => simp [observe, found] at trace
    | some data =>
      cases other : observe tail (step i s) with
      | none => simp [observe, found, other] at trace
      | some rest =>
        have same : (s.rip, i, data) :: rest = events := by simpa [observe, found, other] using trace
        subst events
        exact ⟨⟨data, found, allowed (s.rip, i, data) List.mem_cons_self⟩, ih other (fun e h => allowed e (by simp [h]))⟩

def fromAddresses (ops : List Instr) (pc : Val) (access : List (List DataAccess)) : List Event :=
  match ops, access with
  | i :: tail, a :: rest => (pc, i, a) :: fromAddresses tail (pc + BitVec.ofNat 64 i.len) rest
  | _, _ => []

abbrev slot (write : Bool) (s : Val) : List DataAccess := [⟨write, s, 8⟩]

def entryEvents (pc sp src : Val) : List Event :=
  fromAddresses beforeCall pc
    [slot true (sp - 8#64), slot true (sp - 16#64), slot true (sp - 24#64),
     slot true (sp - 32#64), slot true (sp - 40#64), slot true (sp - 48#64), [],
     slot false (src + 24#64), [], slot true (sp - 88#64),
     slot false (src + 16#64), [], slot true (sp - 80#64),
     slot false (src + 8#64), [], slot true (sp - 72#64),
     slot false src, [], slot true (sp - 64#64), [], []]

def tailEvents (pc sp : Val) : List Event :=
  fromAddresses afterCall pc
    [[], slot false (sp + 40#64), slot false (sp + 48#64), slot false (sp + 56#64),
     slot false (sp + 64#64), slot false (sp + 72#64), slot false (sp + 80#64),
     slot false (sp + 88#64)]

private theorem push_effect (s : Cpu) (r : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.push .q (.reg r), len⟩ s = saveRegister s (r, len) := by
  rw [step_push_reg _ _ live]
  simp [saveRegister, Cpu.getReg, q_trunc, Size.bytes]

private theorem pop_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (safe : ∀ slot ∈ slots, slot.1 ≠ .rsp) :
    observe (slots.map popInstruction ++ [⟨.ret, 1⟩]) s = some (restoreEvents s.rip (stack s) slots) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    rw [List.map_cons, List.cons_append, observe, pop_step _ _ live]
    have running : (restoreSlot s slot).ms = none := live
    have ptr : stack (restoreSlot s slot) = stack s + 8#64 := by
      unfold stack restoreSlot
      rw [Regs.get_set_ne _ _ _ _ (safe _ List.mem_cons_self), Regs.get_set_same]
    rw [ih _ running (fun p h => safe p (List.mem_cons_of_mem _ h)), ptr]
    rfl

private def stackAllocate : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
private def stackRelease : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩

theorem observe_tail (s : Cpu) (live : s.ms = none) :
    observe afterCall s = some (tailEvents s.rip (s.regs.get .rsp)) := by
  change observe (stackRelease :: (returnSlots.map popInstruction ++ [⟨.ret, 1⟩])) s = _
  rw [observe, show step stackRelease s = releaseFrame s 40#64 4 from release_step _ _ _ live]
  have active : (releaseFrame s 40#64 4).ms = none := live
  rw [pop_events _ _ active (by decide +kernel)]
  have ptr : stack (releaseFrame s 40#64 4) = stack s + 40#64 := by simp [stack, releaseFrame, Regs.get_set_same]
  rw [ptr]
  simp only [stack, tailEvents, afterCall, returnCode, returnSlots, restoreEvents, popInstruction,
    releaseFrame, fromAddresses, List.map_cons, List.map_nil, List.cons_append, List.nil_append, BitVec.add_assoc]
  rfl

private theorem push_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    observe (slots.map (fun (r,n) => ⟨.push .q (.reg r), n⟩)) s =
      some (saveEvents s.rip (stack s) slots) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨r,n⟩ := slot
    rw [List.map_cons, observe, push_effect _ _ _ live]
    have live' : (saveRegister s (r,n)).ms = none := live
    rw [ih _ live']
    have ptr : stack (saveRegister s (r,n)) = stack s - 8#64 := by
      simp [stack, saveRegister, Regs.get_set_same]
    rw [ptr]
    rfl

private def operandEvents (pc sp src : Val) : List Event :=
  fromAddresses prepareOperands pc [slot false (src + 24#64), [], slot true sp,
    slot false (src + 16#64), [], slot true (sp + 8#64),
    slot false (src + 8#64), [], slot true (sp + 16#64),
    slot false src, [], slot true (sp + 24#64), [], []]

private theorem observe_word (s : Cpu) (source target n k : Nat) (live : s.ms = none) :
    observe (decodeWord source target n k) s = some (fromAddresses (decodeWord source target n k) s.rip
      [slot false (s.regs.get .rsi + BitVec.ofNat 64 source), [], slot true (s.regs.get .rsp + BitVec.ofNat 64 target)]) := by
  change observe [loadOperand source n, ⟨.bswap .q .rax, 3⟩, saveWord .rsp (BitVec.ofNat 64 target) .rax k] s = _
  simp only [observe, load_effect _ _ _ live, reverse_effect, live]
  simp (config := {decide := true}) [localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, Crypto.X86_64.operandAccess,
    loadOperand, saveWord, fromReg, Ea.addr, Ea.offset, fromAddresses, decodeWord, slot,
    Regs.get_set_ne, Regs.get_set_same]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem observe_operands (s : Cpu) (live : s.ms = none) :
    observe prepareOperands s = some (operandEvents s.rip (s.regs.get .rsp) (s.regs.get .rsi)) := by
  change observe (decodeWord 24 0 4 4 ++ (decodeWord 16 8 4 5 ++ (decodeWord 8 16 4 5 ++
    (decodeWord 0 24 3 5 ++ [⟨.lea .q .rsi (fromReg .rsp), 4⟩, poolAddress])))) s = _
  rw [observe_append (decodeWord 24 0 4 4), word_effect s 24 0 4 4 live, observe_word s 24 0 4 4 live]
  have liveA : (stagedWord s 24 0 4 4).ms = none := (staged_live s 24 0 4 4).trans live
  rw [observe_append (decodeWord 16 8 4 5), word_effect _ 16 8 4 5 liveA, observe_word _ 16 8 4 5 liveA]
  have liveB : (stagedWord (stagedWord s 24 0 4 4) 16 8 4 5).ms = none := (staged_live _ 16 8 4 5).trans liveA
  rw [observe_append (decodeWord 8 16 4 5), word_effect _ 8 16 4 5 liveB, observe_word _ 8 16 4 5 liveB]
  have liveC : (stagedWord (stagedWord (stagedWord s 24 0 4 4) 16 8 4 5) 8 16 4 5).ms = none :=
    (staged_live _ 8 16 4 5).trans liveB
  rw [observe_append (decodeWord 0 24 3 5), word_effect _ 0 24 3 5 liveC, observe_word _ 0 24 3 5 liveC]
  change _ = some (operandEvents s.rip (s.regs.get .rsp) (s.regs.get .rsi))
  have active : (afterWords s).ms = none := (words_live s).trans live
  have tail : observe [⟨.lea .q .rsi (fromReg .rsp), 4⟩, poolAddress] (afterWords s) =
      some [((afterWords s).rip, ⟨.lea .q .rsi (fromReg .rsp), 4⟩, []), ((afterWords s).rip + 4#64, poolAddress, [])] := by
    change observe [⟨.lea .q .rsi {base := some .rsp, disp := 0#64}, 4⟩, poolAddress] _ = _
    simp only [observe, lea_stack, active]
    rfl
  rw [show stagedWord (stagedWord (stagedWord (stagedWord s 24 0 4 4) 16 8 4 5) 8 16 4 5) 0 24 3 5 =
    afterWords s from rfl, tail]
  simp only [operandEvents, prepareOperands, fromAddresses, decodeWord, List.cons_append, List.nil_append,
    words_pc, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsi), BitVec.add_zero, BitVec.add_assoc]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem observe_entry (s : Cpu) (live : s.ms = none) :
    observe beforeCall s = some (entryEvents s.rip (s.regs.get .rsp) (s.regs.get .rsi)) := by
  have split : prologue = saveSlots.map (fun (r,n) => ⟨.push .q (.reg r), n⟩) ++ [stackAllocate] := rfl
  have pushes := Crypto.HMACSHA256.X86_64.run_save_registers saveSlots s live
  change execute (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r), n⟩)) s = _ at pushes
  have prefixPC : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
    rfl
  have active : (framed s).ms = none := live
  rw [beforeCall, observe_append, framed_effect s live, observe_operands _ active, framed_pc, framed_stack, framed_reg s .rsi (by decide),
    split, observe_append, push_events _ _ live, pushes]
  change some (saveEvents s.rip (stack s) saveSlots ++ [((saveSlots.foldl saveRegister s).rip, stackAllocate, [])] ++
    operandEvents (s.rip + 14#64) (locals s) (s.regs.get .rsi)) = _
  rw [prefixPC]
  simp only [entryEvents, beforeCall, prologue, saveSlots, fromAddresses, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, operandEvents, decodeWord, saveEvents, locals, stack, BitVec.sub_sub, BitVec.add_assoc]
  congr <;> bv_omega

end Crypto.Kzg.FrFromDigest.X86_64
