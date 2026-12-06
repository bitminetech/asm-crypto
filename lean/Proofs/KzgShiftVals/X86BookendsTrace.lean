import Proofs.KzgShiftVals.X86Public
import Proofs.KzgFrInverse.X86ReturnProof

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append pure_observe)
open Crypto.Poly1305.X86_64 (move move_effect execute_append)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.Kzg.FrInverse.X86_64 (copyOne copy_one_public insertedLiteral copies_one_effect inserted_pc inserted_live return_public)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)

structure SamePublic {base : Val} (c d : Invocation base) : Prop where
  n : c.n = d.n
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  values : c.cpu.regs.get .rdi = d.cpu.regs.get .rdi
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

private theorem enter_public {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    wrapperEvents enter c.cpu = wrapperEvents enter d.cpu := by
  have shape : enter = (saveSlots.map pushInstruction ++ [reserveInstruction]) ++
      [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx] := rfl
  let body := saveSlots.map pushInstruction ++ [reserveInstruction]
  let tail := [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx]
  have bound : body.all (fun i => Crypto.Poly1305.X86_64.operationChecked i.op && Crypto.X86_64.linear i) = true := by decide +kernel
  have live (u : Cpu) (active : u.ms = none) : (execute body u).ms = none :=
    Crypto.Poly1305.X86_64.execute_live_before tail (execute body u)
      (by rw [← execute_append, ← show enter = body ++ tail from shape, enter_effect _ active, (enter_fields u).live]; exact active)
  have pc : c.cpu.rip = d.cpu.rip := c.pc.trans d.pc.symm
  have samePC : (execute body c.cpu).rip = (execute body d.cpu).rip := by
    rw [Crypto.X25519.Mul.X86_64.linear_address _ _ bound (live c.cpu c.live),
      Crypto.X25519.Mul.X86_64.linear_address _ _ bound (live d.cpu d.live), pc]
  have tailPublic : publicEvents tail (execute body c.cpu) = publicEvents tail (execute body d.cpu) := by
    apply pure_observe _ (by decide +kernel) samePC
    · rw [← execute_append, ← show enter = body ++ tail from shape, enter_effect _ c.live, (enter_fields c.cpu).live]
      exact c.live
    · rw [← execute_append, ← show enter = body ++ tail from shape, enter_effect _ d.live, (enter_fields d.cpu).live]
      exact d.live
    · intro i h u
      simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> rfl
  rw [scalar_events enter c.cpu (by decide +kernel), scalar_events enter d.cpu (by decide +kernel), shape,
    publicEvents_append body tail c.cpu, publicEvents_append body tail d.cpu]
  exact congrArg₂ List.append (push_public _ c.live d.live pc same.stack) tailPublic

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
    exact f.stack.trans ((congrArg (· - 88#64) same.stack).trans g.stack.symm)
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
  left.stack.trans ((congrArg (· - 88#64) same.stack).trans right.stack.symm)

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
    leave, return_public 40#64 liveS liveT pc stack]

end Crypto.Kzg.ShiftVals.X86_64
