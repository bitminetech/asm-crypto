import Proofs.KzgDomain.Qualified.X86RootsRun

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte savedReg ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (tableArea)
open Crypto.Keccak256 (byteLength)

def reversalEntry (profile : Profile) (base : Val) (s : Cpu) :=
  step (reversalCall profile) (reversalReady profile base s)

def reversalTrace (profile : Profile) (base sp : Val) : List Event :=
  [(base + 32#64, move .rdi .rbx, []),
    (base + 35#64, inputPointer .rsi profile.reversalOrderDelta 35, []),
    (base + 42#64, inputPointer .rdx profile.reversalStrideDelta 42, []),
    (base + 49#64, reversalCall profile, [⟨true, sp - 8#64, 8⟩])]

theorem ready_reversal_stack (profile : Profile) (base : Val) (s : Cpu) :
    (reversalReady profile base s).regs.get .rsp = s.regs.get .rsp := by
  simp only [reversalReady, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ GPR.rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ GPR.rsp), Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ GPR.rsp)]

set_option maxHeartbeats 1800000 in
theorem reversal_trace {profile : Profile} {base : Val} {s : Cpu} (pc : s.rip = base + 32#64) (live : s.ms = none) :
    observations (prepareReversal profile ++ [reversalCall profile]) s = reversalTrace profile base (s.regs.get .rsp) := by
  rw [observations_append, prepare_reversal_effect profile base _ pc live]
  have after : observations [reversalCall profile] (reversalReady profile base s) =
      [(base + 49#64, reversalCall profile, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] := by
    change [((reversalReady profile base s).rip, reversalCall profile,
      [DataAccess.mk true ((reversalReady profile base s).regs.get .rsp - 8#64) 8])] = _
    rw [ready_reversal_stack]
    change [(s.rip + 17#64, reversalCall profile, [DataAccess.mk true (s.regs.get .rsp - 8#64) 8])] = _
    rw [pc, BitVec.add_assoc]
    rfl
  rw [after, prepareReversal, reversalTrace]
  change [(s.rip, _, []), ((step (move .rdi .rbx) s).rip, _, []),
    ((step (inputPointer .rsi profile.reversalOrderDelta 35) (step (move .rdi .rbx) s)).rip, _, [])] ++ _ = _
  rw [move_effect s .rdi .rbx live]
  rw [input_pointer_effect .rsi base _ _ _ (by simp only [pc, BitVec.add_assoc]; rfl) (by exact live)]
  simp only [pc, BitVec.add_assoc]
  rfl

theorem Invocation.root_saved_rbx {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    (rootEntry base s).regs.get .rbx = s.regs.get .rdi := by
  rw [c.root_entry_exact]
  change (((((Crypto.Kzg.FrInverse.X86_64.framed s).regs.set .rbx (s.regs.get .rdi)).set .rsi
    (s.regs.get .rdi)).set .rdi (inputAddress base x86RootsOrderDelta)).set .rsp (childStack s)).get .rbx = _
  rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rbx),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ GPR.rbx), Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ GPR.rbx),
    Regs.get_set_same]

theorem RootsRun.middle_arguments {profile : Profile} {base : Val} {s mid : Cpu} {c : Invocation profile base s} {env : Environment c}
    {tick : Nat} {memory : Mem} {trace : List Event} (root : RootsRun c env tick memory trace mid) :
    mid.rip = base + 32#64 ∧ mid.regs.get .rsp = s.regs.get .rsp - 56#64 ∧ mid.regs.get .rbx = s.regs.get .rdi ∧
      mid.ms = none := by
  refine ⟨root.result.pc.trans c.root_entry_link, ?_, ?_, root.result.live⟩
  · rw [root.result.stack, c.root_entry_stack, childStack]
    rw [show (64#64 : Val) = 56#64 + 8#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  · exact (root.result.saved ⟨0, by decide⟩).trans c.root_saved_rbx

theorem FirstCall.root_fixed {profile : Profile} {base : Val} {s : Cpu} {c : Invocation profile base s} {env : Environment c}
    {before : List Event} {m : Mem} (first : FirstCall c env before m) {mid : Cpu} {rootObs : List Event}
    (root : RootsRun c env before.length m rootObs mid) {r : Region} (listed : r ∈ fixedRegions profile base s)
    (p : Val) (hit : r.Contains p) : mid.mem.read p = s.mem.read p := by
  have held : (scope profile base s).protected p := .inl ⟨_, listed, hit⟩
  have outside : ¬(rootScope base s).exclusive p := by
    intro used
    rcases c.root_exclusive p used with stack | table
    · exact c.frameFixed r listed p ⟨stack, hit⟩
    · exact c.tableFixed r listed p ⟨table, hit⟩
  exact (root.kept p held outside).trans ((first.cells p held).trans (c.root_fixed_bytes listed p hit))

theorem Invocation.reversal_target {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    canonical (reversalBase profile base) = true := by
  simpa using (c.reversalExecute.code 0 (by decide +kernel)).1

theorem first_reversal {profile : Profile} {base : Val} {s mid : Cpu} (c : Invocation profile base s)
    (pc : mid.rip = base + 32#64) (live : mid.ms = none) :
    reversalEntry profile base mid = {(reversalReady profile base mid) with
      mem := (reversalReady profile base mid).mem.writeSize .q (mid.regs.get .rsp - 8#64) (base + 54#64)
      regs := (reversalReady profile base mid).regs.set .rsp (mid.regs.get .rsp - 8#64)
      rip := reversalBase profile base} := by
  have site : (reversalReady profile base mid).rip = base + 49#64 := by
    change mid.rip + 17#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have active : (reversalReady profile base mid).ms = none := live
  rw [reversalEntry, reversalCall, call_effect _ x86ReversalCall base _ site active c.reversal_target,
    ready_reversal_stack, site, BitVec.add_assoc]
  rfl

theorem Invocation.reversal_grants {profile : Profile} {base : Val} {s mid : Cpu} (c : Invocation profile base s)
    (pc : mid.rip = base + 32#64) (stack : mid.regs.get .rsp = s.regs.get .rsp - 56#64) (live : mid.ms = none)
    {e : Event} (seen : e ∈ observations (prepareReversal profile ++ [reversalCall profile]) mid) {a : DataAccess} (member : a ∈ e.2.2) :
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
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 328#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 328 8 (by decide)

theorem FirstCall.second {profile : Profile} {base : Val} {s mid : Cpu} {c : Invocation profile base s} {env : Environment c}
    {before : List Event} {m : Mem} (first : FirstCall c env before m) {rootObs : List Event}
    (root : RootsRun c env before.length m rootObs mid) :
    LinkedReplay (family profile base) c.authority mid
      (observations (prepareReversal profile ++ [reversalCall profile]) mid) (reversalEntry profile base mid) := by
  obtain ⟨pc, stack, dest, live⟩ := root.middle_arguments
  have code : Crypto.X86_64.FieldReplay.loaded profile.bytes base mid := by
    intro j within
    let region := codeRegion profile base
    have listed : region ∈ fixedRegions profile base s := List.mem_cons_of_mem _ List.mem_cons_self
    have hit := caller_region_contains_offset _ (c.fixedValid _ listed) j within
    exact (congrArg UInt8.ofBitVec (first.root_fixed root listed _ hit)).trans (c.parentCode j within)
  have effect : execute (prepareReversal profile ++ [reversalCall profile]) mid = reversalEntry profile base mid := by
    rw [execute_append, prepare_reversal_effect profile base mid pc live]
    rfl
  have active : (reversalEntry profile base mid).ms = none := by
    rw [first_reversal c pc live]
    exact live
  rw [← effect]
  exact fragment_replay (reversal_checked profile) pc code c.wrapper_code
    (fun _ e _ a => c.reversal_grants pc stack live e a) ((congrArg Cpu.ms effect).trans active)

end Crypto.Kzg.Domain.Qualified.X86_64
