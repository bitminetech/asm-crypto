import Proofs.KzgFrToBytes.X86Fragment

namespace Crypto.Kzg.FrToBytes.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (rangeEvents saveSlots saveRegister saveEvents run_save_registers
  returnCode returnSlots releaseFrame release_step restoreEvents popInstruction pop_step restoreSlot)
open Crypto.Kzg.FrCanonical.X86_64 (framed framed_effect framed_pc stack stackAllocate stackRelease)
open Crypto.Poly1305.X86_64 (loadWord saveWord load_word_effect move move_effect)
open Crypto.X86_64 (Event)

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
    (pc + 14#64, move .rbx .rdi, []), (pc + 17#64, prepare[1]!, [])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem prefix_events (s : Cpu) (live : s.ms = none) :
    observations beforeCall s = prefixEvents s.rip (stack s) := by
  have split : Crypto.Kzg.FrCanonical.X86_64.prologue =
      saveSlots.map Crypto.Kzg.FrMul.X86_64.pushInstruction ++ [stackAllocate] := rfl
  have pushed := run_save_registers saveSlots s live
  change execute (saveSlots.map Crypto.Kzg.FrMul.X86_64.pushInstruction) s = _ at pushed
  have pushedPC : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
    rfl
  have active : (framed s).ms = none := live
  change observations (Crypto.Kzg.FrCanonical.X86_64.prologue ++ prepare) s = _
  rw [observations_append, framed_effect _ live, split, observations_append, push_events _ _ live, pushed,
    prefixEvents]
  have entry : observations prepare (framed s) =
      [(s.rip + 14#64, move .rbx .rdi, []), (s.rip + 17#64, prepare[1]!, [])] := by
    simp only [prepare, rangeEvents, move_effect _ _ _ active, framed_pc, BitVec.add_assoc]
    rfl
  rw [entry]
  change _ ++ [((saveSlots.foldl saveRegister s).rip, stackAllocate, [])] ++ _ = _
  rw [pushedPC, List.append_assoc]
  rfl

private def loadLength (i : Nat) : Nat := if i = 0 then 4 else 5
private def storeLength (i : Nat) : Nat := if i = 3 then 3 else 4
private def limbWidth (i : Nat) : Nat := loadLength i + 3 + storeLength i

def limbEvents (i : Nat) (pc sp out : Val) : List Event :=
  let readLen := loadLength i
  let storeLen := storeLength i
  let source := BitVec.ofNat 64 (8 * i)
  let dst := BitVec.ofNat 64 (8 * (3 - i))
  [(pc, loadWord .rax .rsp source readLen, [⟨false, sp + source, 8⟩]),
    (pc + BitVec.ofNat 64 readLen, swap, []),
    (pc + BitVec.ofNat 64 (readLen + 3), saveWord .rbx dst .rax storeLen, [⟨true, out + dst, 8⟩])]

set_option maxRecDepth 12000 in
private theorem limb_events (i : Nat) (s : Cpu) (live : s.ms = none) :
    observations (encodeLimb i) s = limbEvents i s.rip (stack s) (s.regs.get .rbx) := by
  let read := loadWord .rax .rsp (BitVec.ofNat 64 (8 * i)) (loadLength i)
  let write := saveWord .rbx (BitVec.ofNat 64 (8 * (3 - i))) .rax (storeLength i)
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
      some [⟨true, t.regs.get .rbx + BitVec.ofNat 64 (8 * (3 - i)), 8⟩] := by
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

private theorem encoded_pc (s : Cpu) (live : s.ms = none) : (encoded s).rip = s.rip + 46#64 := by
  have pcs (i : Nat) (t : Cpu) (running : t.ms = none) :
      (execute (encodeLimb i) t).rip = t.rip + BitVec.ofNat 64 (limbWidth i) :=
    congrArg Cpu.rip (encode_limb_effect _ _ running)
  have runs (i : Nat) (t : Cpu) (running : t.ms = none) : (execute (encodeLimb i) t).ms = none :=
    (congrArg Cpu.ms (encode_limb_effect _ _ running)).trans running
  change (execute (encodeLimb 0 ++ (encodeLimb 1 ++ (encodeLimb 2 ++ encodeLimb 3))) s).rip = _
  rw [Crypto.Poly1305.X86_64.execute_append, Crypto.Poly1305.X86_64.execute_append,
    Crypto.Poly1305.X86_64.execute_append, pcs 3 _ (runs 2 _ (runs 1 _ (runs 0 _ live))),
    pcs 2 _ (runs 1 _ (runs 0 _ live)), pcs 1 _ (runs 0 _ live), pcs 0 _ live]
  simp only [BitVec.add_assoc]
  rfl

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
  encodingEvents (List.range 4) pc sp out ++ [(pc + 46#64, stackRelease, [])] ++
    restoreEvents (pc + 46#64 + 4#64) (sp + 40#64) returnSlots

set_option maxRecDepth 12000 in
theorem suffix_events (s : Cpu) (input : EncodingInput s) :
    observations afterCall s = suffixEvents s.rip (stack s) (s.regs.get .rbx) := by
  let mid := encoded s
  have enc := encoding_facts s input
  have pc : mid.rip = s.rip + 46#64 := encoded_pc s input.live
  have active := enc.live.trans input.live
  have released : (releaseFrame mid 40#64 4).ms = none := active
  have sp : stack (releaseFrame mid 40#64 4) = stack s + 40#64 := by
    unfold stack releaseFrame
    rw [Regs.get_set_same, enc.stack]
  unfold afterCall suffixEvents encodeCode
  rw [observations_append, encoding_events _ _ input.live]
  change _ ++ observations (stackRelease :: (returnSlots.map popInstruction ++ [⟨.ret, 1⟩])) mid = _
  have restored := pops_events returnSlots _ released (by decide +kernel)
  simp only [observations] at restored
  simp only [observations, rangeEvents]
  rw [show step stackRelease mid = releaseFrame mid 40#64 4 from release_step _ _ _ active, restored, sp, pc]
  simp only [releaseFrame]
  rw [List.append_assoc, pc]
  rfl

end Crypto.Kzg.FrToBytes.X86_64
