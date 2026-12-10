import Proofs.BlsG1Add.X86ADXOutput
import Proofs.BlsFp12Conjugate.X86Copy
import Proofs.BlsG1Neg.X86CopyTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read byteView_read64 byteView_write64 DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word slice_valid slice_inside)
open Crypto.BlsFp12Conjugate.X86_64 (Copied src dst copyWord copy_word)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.BlsG1Double (pointRegion pointValue chosen_point)
open X86 (step_mov_reg_mem)

set_option maxRecDepth 10000 in
private theorem copy_prefix (s : Cpu) (live : s.ms = none)
    (d : (copiedRegion (dst s) 18).Valid) (r : (copiedRegion (src s) 18).Valid)
    (shares : dst s = src s ∨ (copiedRegion (dst s) 18).Disjoint (copiedRegion (src s) 18))
    (n : Nat) (fits : n ≤ 18) :
    Copied s (execute (List.replicate n copyWord).flatten s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [execute], by simp [execute], by simp [execute], live, rfl, rfl, rfl⟩
  | succ n ih =>
    let mid := execute (List.replicate n copyWord).flatten s
    have earlier := ih (by omega)
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    change Copied s (execute copyWord mid) (n + 1)
    obtain ⟨memory, source, target, pc, running, stack, left, right⟩ := copy_word mid earlier.live
    change src (execute copyWord mid) = src mid + 8#64 at source
    change dst (execute copyWord mid) = dst mid + 8#64 at target
    refine ⟨?_, ?_, ?_, ?_, running, stack.trans earlier.stack, left.trans earlier.dstSaved,
      right.trans earlier.srcSaved⟩
    · rw [memory, byteView_write64, byteView_read64]
      change (byteView mid.mem).write64 (dst mid) ((byteView mid.mem).read64 (src mid)) = _
      rw [earlier.source, earlier.target, earlier.memory]
      rw [source_word _ _ _ _ _ _ d r shares (Nat.le_refl _) (by omega)]
      rfl
    · rw [pc, earlier.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [source, earlier.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [target, earlier.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

private theorem word_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ∀ i < 8, canonical (src s + BitVec.ofNat 64 i) = true ∧ a.readable (src s + BitVec.ofNat 64 i))
    (write : ∀ i < 8, canonical (dst s + BitVec.ofNat 64 i) = true ∧ a.writable (dst s + BitVec.ofNat 64 i)) :
    DataGrants a copyWord s := by
  simp only [copyWord, DataGrants]
  refine ⟨⟨[⟨false, src s, 8⟩], ?_, ?_⟩, ⟨⟨[⟨true, dst s, 8⟩], ?_, ?_⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩
  · simp [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, src]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact read _ within
  · rw [step_mov_reg_mem .q .rax _ live rfl]
    simp (config := {decide := true}) [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, dst, Regs.get_set_ne]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact write _ within

def resultCopied (s : Cpu) := execute resultCopy s

private def resultCopyStart (s : Cpu) := execute resultCopySetup s

structure ResultCopyReady {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = resume base 806
  stack : s.regs.get .rsp = (layout c.cpu).work
  output : s.regs.get .r12 = (layout c.cpu).destination
  live : s.ms = none
  placed : Placed base s

structure ResultCopyDone {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = base+1075#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  point : pointValue (byteView t.mem) (layout c.cpu).destination =
    pointValue (byteView s.mem) ((layout c.cpu).work+576#64)
  frame : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p → t.mem.read p = s.mem.read p

private theorem setup_result {base : Val} {c : Invocation base} {s : Cpu} (ready : ResultCopyReady c s) :
    resultCopyStart s = {s with
      regs := (s.regs.set .rcx ((layout c.cpu).work+576#64)).set .rdx (layout c.cpu).destination
      rip := s.rip+12#64} := by
  unfold resultCopyStart resultCopySetup
  simp (config := {decide := true}) [execute,lea_reg,ready.live,ready.stack,ready.output,Regs.get_set_ne,
    BitVec.add_assoc]

theorem copy_result_path {base : Val} (c : Invocation base) {s : Cpu} (ready : ResultCopyReady c s) :
    LinkedReplay (family base) c.authority s (wrapperEvents resultCopy s) (resultCopied s) ∧
      ResultCopyDone c s (resultCopied s) := by
  let start := resultCopyStart s
  have setup := setup_result ready
  have input : src start = (layout c.cpu).work+576#64 := by
    change src (resultCopyStart s) = _
    rw [setup]
    simp (config := {decide := true}) [src,Regs.get_set_ne,Regs.get_set_same]
  have output : dst start = (layout c.cpu).destination := by
    change dst (resultCopyStart s) = _
    rw [setup]
    simp only [dst,Regs.get_set_same]
  have startLive : start.ms = none := (congrArg Cpu.ms setup).trans ready.live
  have startSp : start.regs.get .rsp = s.regs.get .rsp := by
    change (resultCopyStart s).regs.get .rsp = _
    rw [setup]
    simp (config := {decide := true}) [Regs.get_set_ne]
  have inputValid : (pointRegion ((layout c.cpu).work+576#64)).Valid :=
    slice_valid (workRegion (layout c.cpu)) 576 144 (layout_valid c).work (by change _ ≤ 720; decide) (by decide)
  have inputInside (p : Val) (seen : (pointRegion ((layout c.cpu).work+576#64)).Contains p) :
      (stackRegion c.cpu).Contains p :=
    work_inside c p (slice_inside (workRegion (layout c.cpu)) 576 144 (layout_valid c).work (by change _ ≤ 720; decide) (by decide) p seen)
  have setupCopy (n : Nat) (fits : n ≤ 18) : Copied start (execute (List.replicate n copyWord).flatten start) n :=
    copy_prefix start startLive (by rw [output]; exact c.outputValid) (by rw [input]; exact inputValid)
      (by rw [input,output]; exact .inr (fun p hit => c.stackOutput p ⟨inputInside p hit.2,hit.1⟩)) n fits
  have grants (n : Nat) (fits : n ≤ 18) :
      DataGrants c.authority (List.replicate n copyWord).flatten start := by
    induction n with
    | zero => trivial
    | succ n ih =>
      have effect := setupCopy n (by omega)
      simp only [List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,data_grants_append]
      refine ⟨ih (by omega),word_grants _ _ effect.live ?_ ?_⟩
      · intro i within
        rw [effect.source,input,BitVec.add_assoc,← BitVec.ofNat_add]
        exact c.readStack _ (inputInside _ (caller_region_contains_offset _ inputValid _ (by change _ < 144; omega)))
      · intro i within
        rw [effect.target,output,BitVec.add_assoc,← BitVec.ofNat_add]
        exact c.writeOutput _ (caller_region_contains_offset _ c.outputValid _ (by change _ < 144; omega))
  have allowed : DataGrants c.authority resultCopy s := by
    rw [resultCopy,data_grants_append]
    exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,grants 18 (by decide)⟩
  have endCopy := setupCopy 18 (by decide)
  have done : resultCopied s = execute (List.replicate 18 copyWord).flatten start := by
    unfold resultCopied resultCopy
    rw [execute_append]
    rfl
  have mem : byteView (resultCopied s).mem =
      copyWords (byteView s.mem) (layout c.cpu).destination ((layout c.cpu).work+576#64) 18 := by
    rw [done,endCopy.memory,output,input,show start.mem = s.mem by change (resultCopyStart s).mem = _; rw [setup]]
  have live : (resultCopied s).ms = none := by rw [done]; exact endCopy.live
  obtain ⟨_,run,_,rfl⟩ := wrapper_replay scalar_fragments.2.2.2.1 ready.pc (ready.placed.images .wrapper)
    (c.codeRights .wrapper) allowed live
  refine ⟨run,⟨?_,?_,live,?_,?_⟩⟩
  · rw [done,endCopy.pc,show start.rip = s.rip+12#64 from congrArg Cpu.rip setup,ready.pc]
    unfold resume
    bv_omega
  · rw [done,endCopy.stack,startSp]
  · rw [mem]
    exact chosen_point (byteView s.mem) _ _ 0#64 true
  · intro p away
    rw [← byteView_read (resultCopied s).mem p,mem]
    exact (read8_of_cell p (writeWords_outside _ _ _ _ p (caller_outside_delta _ c.outputValid p away))).trans
      (byteView_read s.mem p)

theorem result_copy_public {base : Val} {a b : Invocation base} {s t : Cpu}
    (x : ResultCopyReady a s) (y : ResultCopyReady b t) (same : layout a.cpu = layout b.cpu) :
    wrapperEvents resultCopy s = wrapperEvents resultCopy t := by
  have xSet := setup_result x
  have ySet := setup_result y
  have beginTrace (u : Cpu) (live : u.ms = none) :
      wrapperEvents resultCopySetup u =
        [(u.rip,resultCopySetup[0],[]),(u.rip+8#64,resultCopySetup[1],[])] := by
    simp (config := {decide := true}) [resultCopySetup,wrapperEvents,lea_reg,live,
      Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses]
  have copyTrace (u : Cpu) (live : u.ms = none) :
      wrapperEvents (List.replicate 18 copyWord).flatten u =
        Crypto.BlsG1Neg.X86_64.copyEventsSeries u.rip (src u) (dst u) 18 := by
    have shape : (List.replicate 18 copyWord).flatten = Crypto.BlsG1Neg.X86_64.copySequence 18 := by decide +kernel
    have bridge (ops : List Instr) (v : Cpu) (kind : ∀ i ∈ ops, i ∈ copyWord) :
        wrapperEvents ops v = Crypto.BlsG1Neg.X86_64.observations ops v := by
      induction ops generalizing v with
      | nil => rfl
      | cons i tail ih =>
        have a := kind i (by simp)
        have form : Crypto.P256.ModAdd.X86_64.dataAccesses v i = Crypto.BlsFpNeg.X86_64.localAccesses v i := by
          simp only [copyWord,List.mem_cons,List.not_mem_nil,or_false] at a
          rcases a with rfl | rfl | rfl | rfl <;> rfl
        rw [wrapperEvents,Crypto.BlsG1Neg.X86_64.observations,form,ih _ (fun j h => kind j (List.mem_cons_of_mem _ h))]
    rw [bridge _ _ (by simp),shape]
    exact Crypto.BlsG1Neg.X86_64.copy_sequence_events 18 u live
  rw [resultCopy,wrapper_events_append,wrapper_events_append,beginTrace s x.live,beginTrace t y.live,x.pc,y.pc]
  change _ ++ wrapperEvents _ (resultCopyStart s) = _ ++ wrapperEvents _ (resultCopyStart t)
  rw [copyTrace _ ((congrArg Cpu.ms xSet).trans x.live),copyTrace _ ((congrArg Cpu.ms ySet).trans y.live),
    xSet,ySet,x.pc,y.pc,same]
  simp (config := {decide := true}) [src,dst,Regs.get_set_ne,Regs.get_set_same]

end Crypto.BlsG1Add.Standard.X86_64.ADX
