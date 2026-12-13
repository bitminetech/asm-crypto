import Proofs.KzgShiftVals.X86Public
import Proofs.KzgFrInverse.X86ReturnSupport

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append pure_observe)
open Crypto.Poly1305.X86_64 (move move_effect execute_append)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.Kzg.FrInverse.X86_64 (copyOne insertedLiteral copies_one_effect return_public)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)

structure SamePublic {base : Val} (c d : Invocation base) : Prop where
  n : c.n = d.n
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  values : c.cpu.regs.get .rdi = d.cpu.regs.get .rdi
  countPointer : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi
  factor : c.cpu.regs.get .rdx = d.cpu.regs.get .rdx
  link : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)

private theorem push_public (slots : List (GPR × Nat)) {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    publicEvents (slots.map pushInstruction ++ [reserveInstruction]) s =
      publicEvents (slots.map pushInstruction ++ [reserveInstruction]) t := by
  induction slots generalizing s t with
  | nil =>
    change [(s.rip, _, [])] = [(t.rip, _, [])]
    rw [pc]
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, publicEvents, call_push_step _ _ liveS, call_push_step _ _ liveT]
    have head : (s.rip, pushInstruction slot, (Crypto.Poly1305.X86_64.localAccesses s (pushInstruction slot)).getD []) =
        (t.rip, pushInstruction slot, (Crypto.Poly1305.X86_64.localAccesses t (pushInstruction slot)).getD []) := by
      change (s.rip, pushInstruction slot, [(⟨true, s.regs.get .rsp - 8#64, 8⟩ : DataAccess)]) =
        (t.rip, pushInstruction slot, [(⟨true, t.regs.get .rsp - 8#64, 8⟩ : DataAccess)])
      rw [pc, stack]
    exact congrArg₂ List.cons head (ih liveS liveT (by simp only [saveRegister, pc])
      (by simp only [saveRegister, Regs.get_set_same, stack]))

private def entryTail : List Instr := [move .rbx .rdi, loadCount, move .r12 .rdx]

private theorem entry_tail_events (s : Cpu) (live : s.ms = none) :
    publicEvents entryTail s = [
      (s.rip, move .rbx .rdi, []),
      (s.rip + 3#64, loadCount, [⟨false, s.regs.get .rsi, 8⟩]),
      (s.rip + 6#64, move .r12 .rdx, [])] := by
  let a := step (move .rbx .rdi) s
  let b := step loadCount a
  have first := move_effect s .rbx .rdi live
  have active : a.ms = none := (congrArg Cpu.ms first).trans live
  have second : b = {a with
      regs := a.regs.set .rbp (a.mem.readSize .q (a.regs.get .rsi))
      rip := a.rip + 3#64} := by
    change step loadCount a = _
    rw [loadCount, step_mov_reg_mem .q .rbp _ active rfl]
    simp [Ea.offset, Value.trunc_q, Value.writeView_q]
  have seen : Crypto.Poly1305.X86_64.localAccesses a loadCount = some [⟨false, a.regs.get .rsi, 8⟩] := by
    simp [loadCount, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  change [(s.rip, _, []), (a.rip, _, (Crypto.Poly1305.X86_64.localAccesses a loadCount).getD []),
    (b.rip, _, [])] = _
  rw [seen, second, show a = _ from first]
  simp [Regs.get_set_ne, BitVec.add_assoc]

set_option maxHeartbeats 2500000 in
private theorem enter_public {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    wrapperEvents enter c.cpu = wrapperEvents enter d.cpu := by
  let body := saveSlots.map pushInstruction ++ [reserveInstruction]
  have shape : enter = body ++ entryTail := rfl
  have pc : c.cpu.rip = d.cpu.rip := c.pc.trans d.pc.symm
  have start (u : Cpu) (live : u.ms = none) : execute body u = reservedState u :=
    reserve_fields u live
  have tail : publicEvents entryTail (reservedState c.cpu) = publicEvents entryTail (reservedState d.cpu) := by
    rw [entry_tail_events (reservedState c.cpu) ((reserved_live c.cpu).trans c.live),
      entry_tail_events (reservedState d.cpu) ((reserved_live d.cpu).trans d.live), reserved_pc, reserved_pc, pc,
      reserved_arg c.cpu .rsi (by decide), reserved_arg d.cpu .rsi (by decide), same.countPointer]
  rw [scalar_events enter c.cpu (by decide +kernel), scalar_events enter d.cpu (by decide +kernel), shape,
    publicEvents_append body entryTail c.cpu, publicEvents_append body entryTail d.cpu,
    start _ c.live, start _ d.live]
  exact congrArg₂ List.append (push_public _ c.live d.live pc same.stack) tail

private theorem init_public {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    wrapperEvents seedPower (entered c.cpu) = wrapperEvents seedPower (entered d.cpu) := by
  let s := entered c.cpu
  let t := entered d.cpu
  have f := enter_fields c.cpu
  have g := enter_fields d.cpu
  have sPC : s.rip = base + 23#64 := f.rip.trans (by rw [c.pc])
  have tPC : t.rip = base + 23#64 := g.rip.trans (by rw [d.pc])
  have sLive : s.ms = none := f.live.trans c.live
  have tLive : t.ms = none := g.live.trans d.live
  have a := locate_effect sPC sLive
  have b := locate_effect tPC tLive
  have nextS : (located s).ms = none := (congrArg Cpu.ms a).trans sLive
  have nextT : (located t).ms = none := (congrArg Cpu.ms b).trans tLive
  have nextPC : (located s).rip = (located t).rip := by
    rw [a, b]
    exact congrArg (· + 11#64) (sPC.trans tPC.symm)
  have src : (located s).regs.get .rcx = (located t).regs.get .rcx := by rw [a, b]; simp
  have dst : (located s).regs.get .rdx = (located t).regs.get .rdx := by
    rw [a, b]
    simp only [Regs.get_set_same]
    exact f.stack.trans ((congrArg (· - 120#64) same.stack).trans g.stack.symm)
  have copy := copy_one_public nextS nextT nextPC src dst
  have head : publicEvents locateOne s = publicEvents locateOne t := by
    apply pure_observe _ (by decide +kernel) (sPC.trans tPC.symm) nextS nextT
    intro i h u
    simp only [locateOne, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  have restPC : (insertedLiteral (located s)).rip = (insertedLiteral (located t)).rip := by
    rw [inserted_pc, inserted_pc, nextPC]
  have tail : publicEvents [zeroIndex] (insertedLiteral (located s)) =
      publicEvents [zeroIndex] (insertedLiteral (located t)) := by
    change [((insertedLiteral (located s)).rip, zeroIndex, [])] = [((insertedLiteral (located t)).rip, zeroIndex, [])]
    rw [restPC]
  have shape : seedPower = locateOne ++ (copyOne ++ [zeroIndex]) := rfl
  rw [scalar_events seedPower s (by decide +kernel), scalar_events seedPower t (by decide +kernel), shape,
    publicEvents_append locateOne _ s, publicEvents_append locateOne _ t]
  change publicEvents locateOne s ++ publicEvents (copyOne ++ [zeroIndex]) (located s) =
    publicEvents locateOne t ++ publicEvents (copyOne ++ [zeroIndex]) (located t)
  rw [head, publicEvents_append copyOne _ (located s), publicEvents_append copyOne _ (located t), copy,
    copies_one_effect _ nextS, copies_one_effect _ nextT, tail]

theorem start_public {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    startTrace c.cpu = startTrace d.cpu :=
  congrArg₂ List.append (enter_public same) (init_public same)

theorem same_stack {base : Val} {c d : Invocation base} {s t : Cpu} {i : Nat}
    (same : SamePublic c d) (left : LoopAt c s i) (right : LoopAt d t i) :
    s.regs.get .rsp = t.regs.get .rsp :=
  left.stack.trans ((congrArg (· - 120#64) same.stack).trans right.stack.symm)

theorem finish_public {base : Val} {c d : Invocation base} {s t : Cpu}
    (same : SamePublic c d) (left : LoopAt c s c.n) (right : LoopAt d t d.n) :
    finishTrace s = finishTrace t := by
  obtain ⟨pcS, regsS, _, liveS⟩ := branch_fields left
  obtain ⟨pcT, regsT, _, liveT⟩ := branch_fields right
  have pc : (tested s).rip = (tested t).rip := by
    rw [pcS, pcT, if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _)]
  have stack : (tested s).regs.get .rsp = (tested t).regs.get .rsp := by
    rw [regsS, regsT]
    exact same_stack same left (same.n.symm ▸ right)
  unfold finishTrace
  rw [test_public (left.pc.trans right.pc.symm) left.live right.live,
    scalar_events leave (tested s) (by decide +kernel), scalar_events leave (tested t) (by decide +kernel),
    leave]
  let a := step clearStatus (tested s)
  let b := step clearStatus (tested t)
  obtain ⟨ar, ap, _, al⟩ := clear_status_fields (tested s) liveS
  obtain ⟨br, bp, _, bl⟩ := clear_status_fields (tested t) liveT
  have afterPC : a.rip = b.rip := ap.trans ((congrArg (· + 2#64) pc).trans bp.symm)
  have afterStack : a.regs.get .rsp = b.regs.get .rsp := by
    change (step clearStatus (tested s)).regs.get .rsp = (step clearStatus (tested t)).regs.get .rsp
    rw [ar, br, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), stack]
  have tail := return_public 72#64 al bl afterPC afterStack
  change _ ++ ((tested s).rip, clearStatus, []) :: publicEvents _ a =
    _ ++ ((tested t).rip, clearStatus, []) :: publicEvents _ b
  rw [pc, tail]

end Crypto.Kzg.ShiftVals.X86_64
