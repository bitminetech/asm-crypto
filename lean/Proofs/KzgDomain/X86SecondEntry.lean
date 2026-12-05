import Proofs.KzgDomain.X86RootsRun

set_option autoImplicit false

namespace Crypto.Kzg.Domain.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte savedReg ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.RootsOfUnity.X86_64 (tableArea)
open Crypto.Keccak256 (byteLength)

def reversalEntry (s : Cpu) := step reversalCall (reversalReady s)

def reversalTrace (base sp : Val) : List Event :=
    [(base + 27#64, move .rdi .rbx, []), (base + 30#64, sizeArg, []), (base + 35#64, itemArg, []),
      (base + 40#64, reversalCall, [⟨true, sp - 8#64, 8⟩])]

theorem ready_reversal_stack (s : Cpu) : (reversalReady s).regs.get .rsp = s.regs.get .rsp := by
  simp only [reversalReady, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ GPR.rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ GPR.rsp), Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ GPR.rsp)]

set_option maxHeartbeats 1800000 in
theorem reversal_trace {base : Val} {s : Cpu} (pc : s.rip = base + 27#64) (live : s.ms = none) :
    observations (prepareReversal ++ [reversalCall]) s = reversalTrace base (s.regs.get .rsp) := by
  rw [observations_append, prepare_reversal_effect _ live]
  have after : observations [reversalCall] (reversalReady s) =
      [(base + 40#64, reversalCall, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] := by
    change [((reversalReady s).rip, reversalCall, [DataAccess.mk true ((reversalReady s).regs.get .rsp - 8#64) 8])] = _
    rw [ready_reversal_stack]
    change [(s.rip + 13#64, reversalCall, [DataAccess.mk true (s.regs.get .rsp - 8#64) 8])] = _
    rw [pc, BitVec.add_assoc]
    rfl
  rw [after, prepareReversal, reversalTrace]
  change [_, _, _] ++ _ = _
  have moved : step (move .rdi .rbx) s = {s with regs := s.regs.set .rdi (s.regs.get .rbx), rip := s.rip + 3#64} :=
    move_effect s .rdi .rbx live
  have advanced : (step sizeArg (step (move .rdi .rbx) s)).rip = s.rip + 8#64 := by
    rw [moved, sizeArg, step_mov_reg_imm .d .rsi 4096#64 (by exact live)]
    change s.rip + 3#64 + 5#64 = _
    rw [BitVec.add_assoc]
    rfl
  change [(s.rip, _, []), ((step (move .rdi .rbx) s).rip, _, []),
    ((step sizeArg (step (move .rdi .rbx) s)).rip, _, [])] ++ _ = _
  rw [advanced, moved, pc]
  simp only [BitVec.add_assoc]
  rfl

theorem Invocation.root_saved_rbx {base : Val} {s : Cpu} (c : Invocation base s) :
    (rootEntry s).regs.get .rbx = s.regs.get .rdi := by
  rw [c.root_entry_exact]
  change ((((Crypto.Kzg.FrInverse.X86_64.framed s).regs.set .rbx (s.regs.get .rdi)).set .rsi 4096#64).set .rsp
    (childStack s)).get .rbx = _
  rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rbx), Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ GPR.rbx),
    Regs.get_set_same]

theorem RootsRun.middle_arguments {base : Val} {s mid : Cpu} {c : Invocation base s} {env : Environment c}
    {tick : Nat} {memory : Mem} {trace : List Event} (root : RootsRun c env tick memory trace mid) :
    mid.rip = base + 27#64 ∧ mid.regs.get .rsp = s.regs.get .rsp - 56#64 ∧ mid.regs.get .rbx = s.regs.get .rdi ∧
      mid.ms = none := by
  refine ⟨root.result.pc.trans c.root_entry_link, ?_, ?_, root.result.live⟩
  · rw [root.result.stack, c.root_entry_stack, childStack]
    rw [show (64#64 : Val) = 56#64 + 8#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  · exact (root.result.saved ⟨0, by decide⟩).trans c.root_saved_rbx

theorem FirstCall.root_fixed {base : Val} {s : Cpu} {c : Invocation base s} {env : Environment c}
    {before : List Event} {m : Mem} (first : FirstCall c env before m) {mid : Cpu} {rootObs : List Event}
    (root : RootsRun c env before.length m rootObs mid) {r : Region} (listed : r ∈ fixedRegions base s)
    (p : Val) (hit : r.Contains p) : mid.mem.read p = s.mem.read p := by
  have held : (scope base s).protected p := .inl ⟨_, listed, hit⟩
  have outside : ¬(rootScope base s).exclusive p := by
    intro used
    rcases c.root_exclusive p used with stack | table
    · exact c.frameFixed r listed p ⟨stack, hit⟩
    · exact c.tableFixed r listed p ⟨table, hit⟩
  exact (root.kept p held outside).trans ((first.cells p held).trans (c.root_fixed_bytes listed p hit))

theorem Invocation.reversal_target {base : Val} {s : Cpu} (c : Invocation base s) :
    canonical (reversalBase base) = true := by
  simpa using (c.reversalExecute.code 0 (by decide +kernel)).1

theorem first_reversal {base : Val} {s mid : Cpu} (c : Invocation base s)
    (pc : mid.rip = base + 27#64) (live : mid.ms = none) :
    reversalEntry mid = {(reversalReady mid) with
      mem := (reversalReady mid).mem.writeSize .q (mid.regs.get .rsp - 8#64) (base + 45#64)
      regs := (reversalReady mid).regs.set .rsp (mid.regs.get .rsp - 8#64)
      rip := reversalBase base} := by
  have site : (reversalReady mid).rip = base + 40#64 := by
    change mid.rip + 13#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have active : (reversalReady mid).ms = none := live
  rw [reversalEntry, reversal_call_effect base _ site active c.reversal_target, ready_reversal_stack]

theorem Invocation.reversal_grants {base : Val} {s mid : Cpu} (c : Invocation base s)
    (pc : mid.rip = base + 27#64) (stack : mid.regs.get .rsp = s.regs.get .rsp - 56#64) (live : mid.ms = none)
    {e : Event} (seen : e ∈ observations (prepareReversal ++ [reversalCall]) mid) {a : DataAccess} (member : a ∈ e.2.2) :
    DataPermitted c.authority a := by
  rw [reversal_trace pc live, reversalTrace] at seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · cases member
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [stack, BitVec.sub_sub]
    change DataPermitted c.authority ⟨true, s.regs.get .rsp - 64#64, 8⟩
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 296#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 296 8 (by decide)

theorem FirstCall.second {base : Val} {s mid : Cpu} {c : Invocation base s} {env : Environment c}
    {before : List Event} {m : Mem} (first : FirstCall c env before m) {rootObs : List Event}
    (root : RootsRun c env before.length m rootObs mid) :
    LinkedReplay (family base) c.authority mid
      (observations (prepareReversal ++ [reversalCall]) mid) (reversalEntry mid) := by
  obtain ⟨pc, stack, dest, live⟩ := root.middle_arguments
  have code : Crypto.X86_64.FieldReplay.loaded x86Instructions base mid := by
    intro j within
    let region := codeRegion base
    have listed : region ∈ fixedRegions base s := List.mem_cons_of_mem _ List.mem_cons_self
    have hit := caller_region_contains_offset _ (c.fixedValid _ listed) j within
    exact (congrArg UInt8.ofBitVec (first.root_fixed root listed _ hit)).trans (c.parentCode j within)
  have effect : execute (prepareReversal ++ [reversalCall]) mid = reversalEntry mid := by
    rw [execute_append, prepare_reversal_effect mid live]
    rfl
  have active : (reversalEntry mid).ms = none := by
    rw [first_reversal c pc live]
    exact live
  rw [← effect]
  exact fragment_replay reversal_checked pc code c.wrapper_code
    (fun _ e _ a => c.reversal_grants pc stack live e a) ((congrArg Cpu.ms effect).trans active)

end Crypto.Kzg.Domain.X86_64
