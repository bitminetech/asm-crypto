import Proofs.BlsFpToBytes.X86StandardFragment

namespace Crypto.BlsFpToBytes.X86_64.StandardCall

open X86
open Crypto.BlsFpToBytes.Standard
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (rangeEvents saveSlots saveRegister saveEvents run_save_registers
  returnCode returnSlots releaseFrame release_step restoreEvents popInstruction pop_step restoreSlot)
open Crypto.BlsFpCanonical.X86_64.StandardCall (framed framed_effect framed_pc stack stackAllocate stackRelease)
open Crypto.Poly1305.X86_64 (loadWord saveWord load_word_effect move move_effect)
open Crypto.X86_64 (Event dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)

private theorem push_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    observations (slots.map Crypto.Kzg.FrMul.X86_64.pushInstruction) s = saveEvents s.rip (stack s) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons pair remaining ih =>
    obtain ⟨r,n⟩ := pair
    simp only [List.map_cons, observations, rangeEvents]
    rw [Crypto.Kzg.FrMul.X86_64.call_push_step _ _ live]
    have running : (saveRegister s (r,n)).ms = none := live
    have rest := ih _ running
    simp only [observations] at rest
    rw [rest]
    have sp : stack (saveRegister s (r,n)) = stack s - 8#64 :=
      Regs.get_set_same s.regs .rsp _
    rw [sp]
    rfl

def prefixEvents (pc sp : Val) : List Event :=
  saveEvents pc sp saveSlots ++ [(pc + 10#64, stackAllocate, []),
    (pc + 14#64, move .rbx .rsi, []), (pc + 17#64, prepare[1]!, [])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem prefix_events (s : Cpu) (live : s.ms = none) :
    observations beforeCall s = prefixEvents s.rip (stack s) := by
  have split : Crypto.BlsFpCanonical.X86_64.StandardCall.prologue =
      saveSlots.map Crypto.Kzg.FrMul.X86_64.pushInstruction ++ [stackAllocate] := rfl
  have pushed := run_save_registers saveSlots s live
  change execute (saveSlots.map Crypto.Kzg.FrMul.X86_64.pushInstruction) s = _ at pushed
  have pushedPC : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
    rfl
  have active : (framed s).ms = none := live
  change observations (Crypto.BlsFpCanonical.X86_64.StandardCall.prologue ++ prepare) s = _
  rw [observations_append, framed_effect _ live, split, observations_append, push_events _ _ live, pushed,
    prefixEvents]
  have entry : observations prepare (framed s) =
      [(s.rip + 14#64, move .rbx .rsi, []), (s.rip + 17#64, prepare[1]!, [])] := by
    simp only [prepare, rangeEvents, move_effect _ _ _ active, framed_pc, BitVec.add_assoc]
    rfl
  rw [entry]
  change _ ++ [((saveSlots.foldl saveRegister s).rip, stackAllocate, [])] ++ _ = _
  rw [pushedPC, List.append_assoc]
  rfl

private def loadLength (i : Nat) : Nat := if i = 0 then 4 else 5
private def storeLength (i : Nat) : Nat := if i = 5 then 3 else 4
private def limbWidth (i : Nat) : Nat := loadLength i + 3 + storeLength i

def limbEvents (i : Nat) (pc sp out : Val) : List Event :=
  let readLen := loadLength i
  let storeLen := storeLength i
  let source := BitVec.ofNat 64 (8 * i)
  let dst := BitVec.ofNat 64 (8 * (5 - i))
  [(pc, loadWord .rax .rsp source readLen, [⟨false, sp + source, 8⟩]),
    (pc + BitVec.ofNat 64 readLen, swap, []),
    (pc + BitVec.ofNat 64 (readLen + 3), saveWord .rbx dst .rax storeLen, [⟨true, out + dst, 8⟩])]

set_option maxRecDepth 12000 in
private theorem limb_events (i : Nat) (s : Cpu) (live : s.ms = none) :
    observations (encodeLimb i) s = limbEvents i s.rip (stack s) (s.regs.get .rbx) := by
  let read := loadWord .rax .rsp (BitVec.ofNat 64 (8 * i)) (loadLength i)
  let write := saveWord .rbx (BitVec.ofNat 64 (8 * (5 - i))) .rax (storeLength i)
  have loaded : (step read s).ms = none := by
    dsimp only [read]
    rw [load_word_effect _ _ _ _ _ live]
    exact live
  change observations [read, swap, write] s = _
  simp only [observations, rangeEvents, limbEvents, stack]
  have source (t : Cpu) : Crypto.HMACSHA256.X86_64.localAccesses t read =
      some [⟨false, t.regs.get .rsp + BitVec.ofNat 64 (8 * i), 8⟩] := by
    simp [read, loadWord, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]
  have target (t : Cpu) : Crypto.HMACSHA256.X86_64.localAccesses t write =
      some [⟨true, t.regs.get .rbx + BitVec.ofNat 64 (8 * (5 - i)), 8⟩] := by
    simp [write, saveWord, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]
  simp only [source, target, Option.getD_some, swap, bswap_step _ loaded]
  dsimp only [read]
  rw [load_word_effect _ _ _ _ _ live]
  simp (config := {decide := true}) only [BitVec.ofNat_add, BitVec.add_assoc, Regs.get_set_ne]
  rfl

def encodingEvents : List Nat → Val → Val → Val → List Event
  | [], _, _, _ => []
  | i :: tail, pc, sp, out =>
    limbEvents i pc sp out ++ encodingEvents tail (pc + BitVec.ofNat 64 (limbWidth i)) sp out

private theorem encoding_events (indices : List Nat) (s : Cpu) (live : s.ms = none) :
    observations (indices.flatMap encodeLimb) s = encodingEvents indices s.rip (stack s) (s.regs.get .rbx) := by
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih =>
    have step := encode_limb_effect s i live
    have active : (execute (encodeLimb i) s).ms = none := (congrArg Cpu.ms step).trans live
    have nextPC : (execute (encodeLimb i) s).rip = s.rip + BitVec.ofNat 64 (limbWidth i) := congrArg Cpu.rip step
    rw [List.flatMap_cons, observations_append, limb_events _ _ live, ih _ active,
      encode_limb_rbx _ _ live, nextPC]
    change _ ++ encodingEvents tail _ ((execute (encodeLimb i) s).regs.get .rsp) _ = _
    rw [encode_limb_rsp _ _ live]
    rfl

private theorem encoded_pc (s : Cpu) (live : s.ms = none) : (encoded s).rip = s.rip + 70#64 := by
  have advance (indices : List Nat) (t : Cpu) (active : t.ms = none) :
      (execute (indices.flatMap encodeLimb) t).rip = t.rip + BitVec.ofNat 64 (indices.map limbWidth).sum := by
    induction indices generalizing t with
    | nil => simp [execute]
    | cons i tail ih =>
      let one := execute (encodeLimb i) t
      have step := encode_limb_effect t i active
      have liveOne : one.ms = none := (congrArg Cpu.ms step).trans active
      have pcOne : one.rip = t.rip + BitVec.ofNat 64 (limbWidth i) := congrArg Cpu.rip step
      rw [List.flatMap_cons, Crypto.Poly1305.X86_64.execute_append, ih one liveOne, pcOne]
      simp only [List.map_cons, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]
  exact advance _ s live

private theorem pops_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (safe : ∀ slot ∈ slots, slot.1 ≠ .rsp) :
    observations (slots.map popInstruction ++ [⟨.ret, 1⟩]) s = restoreEvents s.rip (stack s) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot remaining ih =>
    have running : (restoreSlot s slot).ms = none := live
    have sp : stack (restoreSlot s slot) = stack s + 8#64 := by
      unfold stack restoreSlot
      rw [Regs.get_set_ne _ _ _ _ (safe _ List.mem_cons_self), Regs.get_set_same]
    simp only [List.map_cons, List.cons_append, observations, rangeEvents]
    have rest := ih _ running (fun slot h => safe slot (List.mem_cons_of_mem _ h))
    simp only [observations] at rest
    rw [pop_step _ _ live, rest, sp]
    rfl

def suffixEvents (pc sp out : Val) : List Event :=
  encodingEvents (List.range 6) pc sp out ++ [(pc + 70#64, mark, []), (pc + 73#64, stackRelease, [])] ++
    restoreEvents (pc + 73#64 + 4#64) (sp + 56#64) returnSlots

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem suffix_events (s : Cpu) (input : EncodingInput s) :
    observations afterCall s = suffixEvents s.rip (stack s) (s.regs.get .rbx) := by
  let encodedState := encoded s
  let mid := marked encodedState
  have enc := encoding_facts s input
  have encodedPC : encodedState.rip = s.rip + 70#64 := encoded_pc s input.live
  have encLive := enc.live.trans input.live
  have marked := marked_facts encodedState encLive
  have markStep := step_and_reg_op (s := encodedState) (len := 3) .d .rax false (.imm 0) encLive rfl
  have pc : mid.rip = s.rip + 73#64 := by
    change (step mark encodedState).rip = _
    rw [mark, markStep, encodedPC, BitVec.add_assoc]
    rfl
  have active : mid.ms = none := marked.2.2.2
  have released : (releaseFrame mid 56#64 4).ms = none := active
  have sp : stack (releaseFrame mid 56#64 4) = stack s + 56#64 := by
    unfold stack releaseFrame
    rw [Regs.get_set_same, marked.2.1, enc.stack]
  have split : afterCall = encodeCode ++ [mark] ++ returnCode 56 4 := rfl
  rw [split, observations_append, observations_append]
  have markEvents : observations [mark] encodedState = [(encodedState.rip, mark, [])] := by
    simp [observations, rangeEvents, mark, localAccesses, dataAccesses, operandAccess]
  change observations encodeCode s ++ (observations [mark] encodedState ++ observations (returnCode 56 4) mid) = _
  rw [markEvents, encodedPC]
  unfold suffixEvents encodeCode
  rw [encoding_events _ _ input.live]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  change _ ++ (_ :: observations (stackRelease :: (returnSlots.map popInstruction ++ [⟨.ret, 1⟩])) mid) = _
  have restored := pops_events returnSlots _ released (by decide +kernel)
  simp only [observations] at restored
  simp only [observations, rangeEvents]
  rw [show step stackRelease mid = releaseFrame mid 56#64 4 from release_step _ _ _ active, restored, sp, pc]
  simp [releaseFrame, List.append_assoc, localAccesses, stackRelease, dataAccesses, operandAccess, pc]

end Crypto.BlsFpToBytes.X86_64.StandardCall
