import Proofs.X25519Invert.X86NativeResult
import Proofs.X25519Invert.X86PublicLoop
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerStack callerEnter entered_caller_state scalarShape scalar_accesses)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.AES128CTR.X86_64 (observations ctrAccesses ctr_scalar_accesses checkPublicFragment
  PublicRegisters caller_enter_public caller_return_public)

private theorem scalar_trace (ops : List Instr) (s : Cpu)
    (forms : ops.all (fun i => (scalarShape i.op).isSome) = true) : publicEvents ops s = observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨shape, _⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp forms i List.mem_cons_self)
    have scalar : Crypto.X86_64.ScalarLeaf i := ⟨shape.val, shape.property⟩
    rw [publicEvents, observations, scalar_accesses scalar, ctr_scalar_accesses scalar,
      ih _ (List.all_eq_true.mpr fun j hj => List.all_eq_true.mp forms j (List.mem_cons_of_mem _ hj))]

private theorem pair_registers {s t : Cpu} {first second : GPR}
    (pc : s.rip = t.rip) (one : s.regs.get first = t.regs.get first) (two : s.regs.get second = t.regs.get second) :
    PublicRegisters [first, second] s t := by
  refine ⟨pc, ?_⟩
  intro reg included
  simp only [List.mem_cons, List.not_mem_nil, or_false] at included
  rcases included with rfl | rfl
  · exact one
  · exact two

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rsi = t.regs.get .rsi
  output : s.regs.get .rdi = t.regs.get .rdi
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

private theorem entry_public {s t : Cpu} (same : SamePublic s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (doneS : (entryHead s).ms = none) (doneT : (entryHead t).ms = none) :
    entryEvents s = entryEvents t := by
  have enter := caller_enter_public 72#64 4 same.pc same.stack liveS liveT
  have sameStack : callerStack s 72#64 = callerStack t 72#64 := by simp only [callerStack, same.stack]
  obtain ⟨_, pS, rS, _⟩ := entered_caller_state s 72#64 4
  obtain ⟨_, pT, rT, _⟩ := entered_caller_state t 72#64 4
  have pc : (entryState s).rip = (entryState t).rip :=
    pS.trans ((congrArg (· + (10#64 + BitVec.ofNat 64 4)) same.pc).trans pT.symm)
  have stack : (entryState s).regs.get .rsp = (entryState t).regs.get .rsp := by
    rw [show (entryState s).regs = _ from rS, show (entryState t).regs = _ from rT, Regs.get_set_same, Regs.get_set_same, sameStack]
  have input : (entryState s).regs.get .rsi = (entryState t).regs.get .rsi := by
    rw [show (entryState s).regs = _ from rS, show (entryState t).regs = _ from rT,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi), Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi), same.input]
  have body := (Crypto.AES128CTR.X86_64.public_fragment (ops := entryBody) (pair_registers pc stack input)
    (by decide +kernel) doneS doneT).1
  have enterForms : (callerEnter 72#64 4).all (fun i => (scalarShape i.op).isSome) = true := by decide +kernel
  have bodyForms : entryBody.all (fun i => (scalarShape i.op).isSome) = true := by decide +kernel
  unfold entryEvents
  rw [scalar_trace _ _ enterForms, scalar_trace _ _ enterForms, scalar_trace _ _ bodyForms, scalar_trace _ _ bodyForms,
    enter, body]

theorem boundary_public {base : Val} {a b : Authority} {s t : Cpu} (same : SamePublic s t)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (codeS : CodeState base s) (codeT : CodeState base t) (rightsS : CodeRights base a) (rightsT : CodeRights base b)
    (tableS : TableRights base a) (tableT : TableRights base b) (regionsS : EntryRegions a s) (regionsT : EntryRegions b t)
    (pcS : s.rip = base) (pcT : t.rip = base) :
    boundaryEvents s = boundaryEvents t := by
  have left := entry_replay s pcS liveS codeS rightsS regionsS
  have right := entry_replay t pcT liveT codeT rightsT regionsT
  have initialStack : callerStack s 72#64 = callerStack t 72#64 := by simp only [callerStack, same.stack]
  have localSP := left.stack.trans (initialStack.trans right.stack.symm)
  have code0 := left.path.keeps_images codeS rightsS tableS
  have code1 := right.path.keeps_images codeT rightsT tableT
  have grants0 := loop_grants regionsS left.stack
  have grants1 := loop_grants regionsT right.stack
  have loop := loop_public _ _ 254 (by decide) left.start right.start left.counter right.counter left.live right.live
    localSP code0 code1 rightsS rightsT tableS tableT grants0 grants1
  obtain ⟨_, end0, stack0, dst0, done0⟩ := loop_replay _ 254 (by decide) left.start left.counter left.live code0 rightsS tableS grants0
  obtain ⟨_, end1, stack1, dst1, done1⟩ := loop_replay _ 254 (by decide) right.start right.counter right.live code1 rightsT tableT grants1
  have out0 := finish_control (loopEnd s) done0
  have out1 := finish_control (loopEnd t) done1
  have atFinish : (loopEnd s).rip = (loopEnd t).rip := end0.trans end1.symm
  have stack : (loopEnd s).regs.get .rsp = (loopEnd t).regs.get .rsp := stack0.trans (localSP.trans stack1.symm)
  have dst := dst0.trans (left.result.trans (same.output.trans (right.result.symm.trans dst1.symm)))
  have finishPublic := (Crypto.AES128CTR.X86_64.public_fragment (ops := finishBody) (pair_registers atFinish stack dst)
    (by decide +kernel) out0.2.2 out1.2.2).1
  have returnPC := out0.1.trans ((congrArg (· + 35#64) atFinish).trans out1.1.symm)
  have returnSP := out0.2.1.trans (stack.trans out1.2.1.symm)
  have ret := caller_return_public 72#64 4 returnPC returnSP out0.2.2 out1.2.2
  have endForms : finishBody.all (fun i => (scalarShape i.op).isSome) = true := by decide +kernel
  have retForms : (returnCode 72#64 4).all (fun i => (scalarShape i.op).isSome) = true := by decide +kernel
  unfold boundaryEvents beforeReturn
  rw [entry_public same liveS liveT left.live right.live, loop,
    scalar_trace _ _ endForms, scalar_trace _ _ endForms, finishPublic,
    scalar_trace _ _ retForms, scalar_trace _ _ retForms, ret]

end Crypto.X25519.Invert.X86_64
