import Proofs.Secp256k1ModPow.X86PublicLoop

namespace Crypto.Secp256k1.ModPow.X86_64

open Crypto.Ed25519.ScalarMul.X86_64 (returnCode successFrame success_effect)
open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction push_observe restore_observe observe)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction)
open Crypto.Poly1305.X86_64 (move move_effect localAccesses execute_append)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)

structure PublicPointers (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  left : s.regs.get .rdi = t.regs.get .rdi
  right : s.regs.get .rsi = t.regs.get .rsi
  table : s.regs.get .rdx = t.regs.get .rdx
  result : s.regs.get .rcx = t.regs.get .rcx

structure SamePublic {base : Val} (a b : Invocation base) : Prop where
  pointers : PublicPointers a.cpu b.cpu
  exponent : initialExp a.cpu = initialExp b.cpu
  returnAddress : a.cpu.mem.readSize .q (returnSlot a.cpu).base =
    b.cpu.mem.readSize .q (returnSlot b.cpu).base

private theorem pushes_are_observed (slots : List (GPR × Nat)) (s : Cpu) :
    publicEvents (slots.map pushInstruction) s = observe (slots.map pushInstruction) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change (s.rip, pushInstruction slot, (localAccesses s (pushInstruction slot)).getD []) ::
        publicEvents (tail.map pushInstruction) (step (pushInstruction slot) s) =
      (s.rip, pushInstruction slot, (Crypto.Kzg.FrMul.X86_64.dataAccesses s (pushInstruction slot)).getD []) ::
        observe (tail.map pushInstruction) (step (pushInstruction slot) s)
    rw [ih]
    rfl

private theorem pops_are_observed (slots : List (GPR × Nat)) (s : Cpu) :
    publicEvents (slots.map popInstruction ++ [returnInstr]) s = observe (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change (s.rip, popInstruction slot, (localAccesses s (popInstruction slot)).getD []) ::
        publicEvents (tail.map popInstruction ++ [returnInstr]) (step (popInstruction slot) s) =
      (s.rip, popInstruction slot, (Crypto.Kzg.FrMul.X86_64.dataAccesses s (popInstruction slot)).getD []) ::
        observe (tail.map popInstruction ++ [returnInstr]) (step (popInstruction slot) s)
    rw [ih]
    rfl

private theorem allocation_public {s t : Cpu} (a : s.ms = none) (b : t.ms = none) (pc : s.rip = t.rip) :
    publicEvents allocate s = publicEvents allocate t := by
  have stack_empty (u : Cpu) : localAccesses u (stackChange .sub) = some [] := rfl
  have move_empty (u : Cpu) (d r : GPR) : localAccesses u (move d r) = some [] := rfl
  simp only [allocate, publicEvents, stack_empty, move_empty, Option.getD_some, sub_stack, move_effect, a, b, pc]

private theorem counter_public {s t : Cpu} (pc : s.rip = t.rip) :
    publicEvents [counterInit] s = publicEvents [counterInit] t := by
  change [(s.rip, counterInit, [])] = [(t.rip, counterInit, [])]
  rw [pc]

attribute [local irreducible] opened in
private theorem opening_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    publicEvents enter a.cpu = publicEvents enter b.cpu := by
  let s := opened a.cpu
  let t := opened b.cpu
  let aBase := execute copyBase s
  let bBase := execute copyBase t
  let aOne := execute copyOne aBase
  let bOne := execute copyOne bBase
  have atEntry := a.pc.trans b.pc.symm
  have pushes : publicEvents Crypto.P256.ModMul.X86_64.pushCode a.cpu =
      publicEvents Crypto.P256.ModMul.X86_64.pushCode b.cpu := by
    rw [push_shape, pushes_are_observed, pushes_are_observed]
    exact push_observe saveSlots a.live b.live atEntry same.pointers.stack
  obtain ⟨pa, la⟩ := push_control a.cpu a.live
  obtain ⟨pb, lb⟩ := push_control b.cpu b.live
  have allocate := allocation_public la lb (pa.trans ((congrArg (fun p => p + 10#64) atEntry).trans pb.symm))
  have openedPC := a.opened_state.pc.trans ((congrArg (fun p => p + 23#64) atEntry).trans b.opened_state.pc.symm)
  have openedSP : s.regs.get .rsp = t.regs.get .rsp :=
    a.opened_state.stack.trans ((congrArg (fun p => p - 152#64) same.pointers.stack).trans b.opened_state.stack.symm)
  have openedSrc : s.regs.get .rdi = t.regs.get .rdi :=
    a.opened_state.input.trans (same.pointers.left.trans b.opened_state.input.symm)
  have tables : s.regs.get .r12 = t.regs.get .r12 :=
    a.opened_state.table.trans (same.pointers.table.trans b.opened_state.table.symm)
  let loads := fun (i : Nat) => if i = 0 then 3 else 4
  let stores := fun (i : Nat) => if i = 0 then 4 else 5
  have bases := copy_public .rdi .rsp 0 0 loads stores 4 a.opened_state.live b.opened_state.live
    (by decide) (by decide) openedPC openedSrc openedSP
  have r : CopyControl s aBase (copyWidth loads stores 4) :=
    copy_control s .rdi .rsp 0 0 loads stores 4 a.opened_state.live (by decide)
  have r' : CopyControl t bBase (copyWidth loads stores 4) :=
    copy_control t .rdi .rsp 0 0 loads stores 4 b.opened_state.live (by decide)
  have copiedPC := r.pc.trans ((congrArg (fun p => p + copyWidth loads stores 4) openedPC).trans r'.pc.symm)
  have copiedStack := (r.regs .rsp (by decide)).trans (openedSP.trans (r'.regs .rsp (by decide)).symm)
  have copiedTable := (r.regs .r12 (by decide)).trans (tables.trans (r'.regs .r12 (by decide)).symm)
  have setOne := copy_public .r12 .rsp 40 32 (fun _ => 5) (fun _ => 5) 4 r.live r'.live (by decide) (by decide)
    copiedPC copiedTable copiedStack
  have q : CopyControl aBase aOne (copyWidth (fun _ => 5) (fun _ => 5) 4) :=
    copy_control aBase .r12 .rsp 40 32 (fun _ => 5) (fun _ => 5) 4 r.live (by decide)
  have q' : CopyControl bBase bOne (copyWidth (fun _ => 5) (fun _ => 5) 4) :=
    copy_control bBase .r12 .rsp 40 32 (fun _ => 5) (fun _ => 5) 4 r'.live (by decide)
  have idx := counter_public (q.pc.trans
    ((congrArg (fun p => p + copyWidth (fun _ => 5) (fun _ => 5) 4) copiedPC).trans q'.pc.symm))
  have copyA : publicEvents copyBase s = publicEvents copyBase t := bases
  have copyB : publicEvents copyOne aBase = publicEvents copyOne bBase := setOne
  have parts (u : Cpu) : publicEvents enter u =
      (publicEvents Crypto.P256.ModMul.X86_64.pushCode u ++
        publicEvents Crypto.Secp256k1.ModPow.X86_64.allocate (execute Crypto.P256.ModMul.X86_64.pushCode u)) ++
      ((publicEvents copyBase (opened u) ++ publicEvents copyOne (execute copyBase (opened u))) ++
        publicEvents [counterInit] (execute copyOne (execute copyBase (opened u)))) := by
    simp only [entry_split, publicEvents_append, opened_exec, execute_append copyBase copyOne]
  rw [parts, parts]
  exact congrArg₂ List.append (congrArg₂ List.append pushes allocate)
    (congrArg₂ List.append (congrArg₂ List.append copyA copyB) idx)

private theorem release_public {s t : Cpu} (pc : s.rip = t.rip) :
    publicEvents popLocal s = publicEvents popLocal t := by
  change [(s.rip, stackChange .add, [])] = [(t.rip, stackChange .add, [])]
  rw [pc]

private theorem closing_events {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (dest : s.regs.get .rbx = t.regs.get .rbx) (alive : s.ms = none) (awake : t.ms = none) :
    publicEvents leave s = publicEvents leave t := by
  let aa := execute outputCopy s
  let bb := execute outputCopy t
  let ca := X86.step returnCode aa
  let cb := X86.step returnCode bb
  let u := execute popLocal ca
  let v := execute popLocal cb
  let loads := fun (_ : Nat) => 5
  let stores := fun (i : Nat) => if i = 0 then 3 else 4
  have head : publicEvents outputCopy s = publicEvents outputCopy t :=
    copy_public .rsp .rbx 32 0 loads stores 4 alive awake (by decide) (by decide) pc stack dest
  have one : CopyControl s aa (copyWidth loads stores 4) := copy_control s .rsp .rbx 32 0 loads stores 4 alive (by decide)
  have two : CopyControl t bb (copyWidth loads stores 4) := copy_control t .rsp .rbx 32 0 loads stores 4 awake (by decide)
  have copyPC := one.pc.trans ((congrArg (fun p => p + copyWidth loads stores 4) pc).trans two.pc.symm)
  have copySP := (one.regs .rsp (by decide)).trans (stack.trans (two.regs .rsp (by decide)).symm)
  obtain ⟨_, eqA, okA, _⟩ := successFrame aa one.live
  obtain ⟨_, eqB, okB, _⟩ := successFrame bb two.live
  have caPC : ca.rip = cb.rip := by
    unfold ca cb
    rw [success_effect _ one.live, success_effect _ two.live]
    exact congrArg (fun p => p + 2#64) copyPC
  have caSP := eqA.trans (copySP.trans eqB.symm)
  have pop : publicEvents ([returnCode] ++ popLocal) aa = publicEvents ([returnCode] ++ popLocal) bb := by
    rw [publicEvents_append, publicEvents_append]
    have first : publicEvents [returnCode] aa = publicEvents [returnCode] bb := by
      change [(aa.rip, returnCode, [])] = [(bb.rip, returnCode, [])]
      rw [copyPC]
    exact congrArg₂ List.append first (release_public caPC)
  have ru := add_stack ca okA
  have rv := add_stack cb okB
  have lastPC : u.rip = v.rip := (congrArg Cpu.rip ru).trans ((congrArg (fun p => p + 4#64) caPC).trans
    (congrArg Cpu.rip rv).symm)
  have lastSP : u.regs.get .rsp = v.regs.get .rsp := by
    unfold u v
    rw [ru, rv, Regs.get_set_same, Regs.get_set_same, caSP]
  have last : publicEvents Crypto.P256.ModMul.X86_64.restore u = publicEvents Crypto.P256.ModMul.X86_64.restore v := by
    rw [restore_shape, pops_are_observed, pops_are_observed]
    exact restore_observe returnSlots ((congrArg Cpu.ms ru).trans okA) ((congrArg Cpu.ms rv).trans okB)
      lastPC lastSP (by decide)
  rw [exit_shape, publicEvents_append, publicEvents_append _ _ t, execute_append, execute_append]
  rw [publicEvents_append outputCopy, publicEvents_append outputCopy]
  exact congrArg₂ List.append (congrArg₂ List.append head pop) last

attribute [local irreducible] Invocation.loopEnd in
private theorem closing_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    publicEvents leave a.loopEnd = publicEvents leave b.loopEnd :=
  closing_events (a.loop_pc.trans b.loop_pc.symm)
    (a.loop_stack.trans ((congrArg (fun p => p - 152#64) same.pointers.stack).trans b.loop_stack.symm))
    (a.loop_dest.trans (same.pointers.result.trans b.loop_dest.symm)) a.loop_completed.live b.loop_completed.live

attribute [local irreducible] Invocation.loopStart in
theorem Invocation.public_trace {base : Val} {a b : Invocation base} (same : SamePublic a b) : a.trace = b.trace := by
  have pub : PublicLoop a.loopStart b.loopStart := by
    have both (r : GPR) (kept : r ≠ .rax) (idx : r ≠ .r13)
        (agree : (opened a.cpu).regs.get r = (opened b.cpu).regs.get r) :
        a.loopStart.regs.get r = b.loopStart.regs.get r :=
      (a.entered.retained r kept idx).trans (agree.trans (b.entered.retained r kept idx).symm)
    refine ⟨a.loop_start_pc.trans b.loop_start_pc.symm, both .rsp (by decide) (by decide) ?_,
      both .rbx (by decide) (by decide) ?_, both .rbp (by decide) (by decide) ?_,
      both .r12 (by decide) (by decide) ?_, a.ready_exponent_value.trans (same.exponent.trans b.ready_exponent_value.symm)⟩
    · rw [a.opened_state.stack, b.opened_state.stack, same.pointers.stack]
    · rw [a.opened_state.output, b.opened_state.output, same.pointers.result]
    · rw [a.opened_state.exponent, b.opened_state.exponent, same.pointers.right]
    · rw [a.opened_state.table, b.opened_state.table, same.pointers.table]
  have middle := loop_public a.round_code 256 a.loopStart b.loopStart (by decide) pub (fun _ => a.loop_start_pc)
    a.entered.live b.entered.live (fun _ => a.entered.index) (fun _ => b.entered.index) a.ready_round b.ready_round
  simp only [Invocation.trace, opening_public same, middle, closing_public same]

end Crypto.Secp256k1.ModPow.X86_64
