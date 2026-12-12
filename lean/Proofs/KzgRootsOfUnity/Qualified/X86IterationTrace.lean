import Proofs.KzgRootsOfUnity.Qualified.X86Iteration


set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.KzgBitReversal.X86_64 (compare_effect)
open Crypto.Poly1305 (addWord_add)

theorem test_events_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents testIndex s = publicEvents testIndex t := by
  let cmp := Crypto.KzgBitReversal.X86_64.compare .r12 .rbp
  let branch : Instr := ⟨.jcc .ae 30#64, 2⟩
  change [(s.rip, cmp, ([] : List DataAccess)), ((step cmp s).rip, branch, [])] =
    [(t.rip, cmp, []), ((step cmp t).rip, branch, [])]
  rw [show step cmp s = _ from compare_effect s .r12 .rbp ls,
    show step cmp t = _ from compare_effect t .r12 .rbp lt]
  simp only [pc]

theorem advance_events_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents advanceIndex s = publicEvents advanceIndex t := by
  let add : Instr := ⟨.bin .add .q (.reg .r12) (.imm 1), 4⟩
  let jump : Instr := ⟨.jmp (.rel (-35#64)), 2⟩
  change [(s.rip, add, ([] : List DataAccess)), ((step add s).rip, jump, [])] =
    [(t.rip, add, []), ((step add t).rip, jump, [])]
  have placed (u : Cpu) (live : u.ms = none) : (step add u).rip = u.rip + 4#64 := by
    dsimp only [add]
    rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl]
    rfl
  rw [placed _ ls, placed _ lt, pc]

theorem call_events {s t : Cpu} (delta : Int) (site : Nat) (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    publicEvents [nearCall delta site] s = publicEvents [nearCall delta site] t := by
  change [(s.rip, nearCall delta site, [DataAccess.mk true (s.regs.get .rsp - 8#64) 8])] = _
  change _ = [(t.rip, nearCall delta site, [DataAccess.mk true (t.regs.get .rsp - 8#64) 8])]
  rw [pc, stack]

theorem product_code_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents productCode s = publicEvents productCode t := by
  have ⟨a, p, _, liveA⟩ := loop_args s ls
  have ⟨b, q, _, liveB⟩ := loop_args t lt
  have h : publicEvents loopArguments s = publicEvents loopArguments t := by
    apply pure_observe _ (by decide +kernel) pc liveA liveB
    intro i used u
    simp only [loopArguments, List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;> rfl
  have pc' : (execute loopArguments s).rip = (execute loopArguments t).rip := p.trans ((congrArg (· + 19#64) pc).trans q.symm)
  have stack : (execute loopArguments s).regs.get .rsp = (execute loopArguments t).regs.get .rsp := by
    rw [a, b]
    simpa (config := {decide := true}) [Regs.get_set_ne] using sp
  unfold productCode
  rw [publicEvents_append, publicEvents_append, h, call_events _ _ pc' stack]

theorem iteration_events_public {base : Val} {s t u v x y : Cpu} {order i : Nat}
    {a : ScopedInvocation base s order} {b : ScopedInvocation base t order}
    (left : LoopStart a u i) (right : LoopStart b v i)
    (runA : IterationTrace base a.authority u x i) (runB : IterationTrace base b.authority v y i)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (table : s.regs.get .rsi = t.regs.get .rsi)
    (more : i < order) (fits : order ≤ 2 ^ 32) :
    iterationEvents u = iterationEvents v := by
  have target := ((a.code .roots).code 0xc7 (by decide +kernel)).1
  have pcA := guard_pc left.pc left.live left.index left.orderReg more.le fits target
  have pcB := guard_pc right.pc right.live right.index right.orderReg more.le fits target
  have exitA : u.rip + 35#64 = base + 0xc7#64 := by rw [left.pc, BitVec.add_assoc]; rfl
  have exitB : v.rip + 35#64 = base + 0xc7#64 := by rw [right.pc, BitVec.add_assoc]; rfl
  have guardA := guard_effect u left.live (exitA.symm ▸ target)
  have guardB := guard_effect v right.live (exitB.symm ▸ target)
  have sp := left.stack.trans ((congrArg (· - 120#64) stack).trans right.stack.symm)
  have dst := left.table.trans (table.trans right.table.symm)
  have guardedSP : (afterGuard u).regs.get .rsp = (afterGuard v).regs.get .rsp := by
    rw [show (afterGuard u).regs = u.regs from guardA.2.1, show (afterGuard v).regs = v.regs from guardB.2.1]
    exact sp
  have params : Crypto.Kzg.FrMul.X86_64.PublicPointers (loopProduct u) (loopProduct v) :=
    ⟨runA.args.stack.trans ((congrArg (· - 8#64) sp).trans runB.args.stack.symm),
      runA.args.dest.trans ((congrArg (fun p => (element p i).base) dst).trans runB.args.dest.symm),
      runA.args.previous.trans ((congrArg (fun p => (element p (i - 1)).base) dst).trans runB.args.previous.symm),
      runA.args.root.trans ((congrArg (· + 32#64) sp).trans runB.args.root.symm)⟩
  unfold iterationEvents multiplyFrontEvents
  rw [test_events_public (left.pc.trans right.pc.symm) left.live right.live,
    product_code_public (pcA.trans pcB.symm) guardedSP guardA.2.2.2 guardB.2.2.2,
    Crypto.Kzg.FrMul.X86_64.public_trace runA.input runB.input params,
    advance_events_public (runA.returnPC.trans runB.returnPC.symm) runA.live runB.live]

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
