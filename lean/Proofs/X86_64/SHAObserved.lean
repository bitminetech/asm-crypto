import Proofs.X86_64.SHANativeCall
import Proofs.X86_64.Observations

namespace Crypto.X86_64.SHA

open X86
open Crypto.ARM64.Imported (InstructionObservation)

def accessTrace (i : Instr) (s : Cpu) : Option (List Crypto.ARM64.Imported.DataAccess) :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vload _ _ ea => some [⟨false, ea.addr s nr, 16⟩]
  | .vstore _ ea _ => some [⟨true, ea.addr s nr, 16⟩]
  | .vmov .. | .vbin .. | .vshuf .. | .vshufb .. | .valignr .. | .vsha .. => some []
  | _ => Crypto.X86_64.dataAccesses i s

structure Event where
  instruction : Instr
  observation : InstructionObservation

def Event.of (i : Instr) (s after : Cpu)
    (accesses : List Crypto.ARM64.Imported.DataAccess) : Event :=
  ⟨i, ⟨s.rip, after.rip, s.regs.get .rsp, after.regs.get .rsp, accesses⟩⟩

def runObserved (base : Val) : Nat → Cpu → Option (Cpu × List Event)
  | 0, _ => none
  | fuel+1, s => do
    let i ← fetch base s
    let after ← stepLoaded base s
    let accesses ← accessTrace i s
    let event := Event.of i s after accesses
    if i.op = .ret then return (after, [event])
    let (out, events) ← runObserved base fuel after
    return (out, event :: events)

private def notReturn (i : Instr) : Bool := decide (i.op ≠ .ret)

private theorem block_no_return (n : Nat) : (blockLoopCode n).all notReturn = true := by
  have check : (blockLoopCode 1).all notReturn = true := by decide +kernel
  simp only [blockLoopCode, List.all_append, Bool.and_eq_true] at check
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    simp only [blockLoopCode, List.all_append, Bool.and_eq_true, ih, and_true]
    exact check.1

private theorem copy_no_return (n : Nat) : (copyPrefixCode n).all notReturn = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copyPrefixCode, List.replicate_succ, List.flatten_cons, List.all_append, Bool.and_eq_true]
    exact ⟨by decide +kernel, ih⟩

private theorem suffix_no_return (n : Nat) : (suffixCode n).all notReturn = true := by
  rw [suffixCode_cases]
  split <;> decide +kernel

private theorem native_tape_first_return (data : ByteArray) :
    ∃ earlier ret, nativeCallCode data = earlier ++ [ret] ∧ earlier.all notReturn = true ∧ ret.op = .ret := by
  let final := digestReturn.dropLast
  let earlier := paddingCode data ++ readInitialState ++
    (preparedLoopsCode (data.size / 64) (Crypto.ARM64.Imported.paddingBlockCount data) ++ digestInterleave ++ final)
  let ret : Instr := ⟨.ret, 1⟩
  have tail : digestReturn = final ++ [ret] := by decide +kernel
  refine ⟨earlier, ret, ?_, ?_, rfl⟩
  · simp only [earlier, nativeCallCode, preparedCallCode, tail, List.append_assoc]
  · simp only [earlier, paddingCode, preparedLoopsCode, List.all_append, block_no_return, copy_no_return,
      suffix_no_return, Bool.and_eq_true, true_and]
    all_goals decide +kernel

private theorem access_total (i : Instr) (s : Cpu) (h : (accessTrace i s).isSome) :
    ∃ accesses, accessTrace i s = some accesses := by
  cases eq : accessTrace i s with
  | none => simp [eq] at h
  | some xs => exact ⟨xs,rfl⟩

private def observedForm (i : Instr) : Bool :=
  (accessTrace i default).isSome

private theorem access_defined (i : Instr) (s : Cpu) (h : observedForm i = true) :
    ∃ accesses, accessTrace i s = some accesses := by
  apply access_total i s
  rcases i with ⟨op,len⟩
  cases op <;> try exact h
  all_goals try (cases ‹Size› <;> cases ‹Operand› <;> exact h)
  all_goals cases ‹JmpTarget› <;> exact h

private theorem block_observed (n : Nat) : (blockLoopCode n).all observedForm = true := by
  have check : (blockLoopCode 1).all observedForm = true := by decide +kernel
  simp only [blockLoopCode, List.all_append, Bool.and_eq_true] at check
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    simp only [blockLoopCode, List.all_append, Bool.and_eq_true, ih, and_true]
    exact check.1

private theorem copy_observed (n : Nat) : (copyPrefixCode n).all observedForm = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copyPrefixCode, List.replicate_succ, List.flatten_cons, List.all_append, Bool.and_eq_true]
    exact ⟨by decide +kernel, ih⟩

private theorem suffix_observed (n : Nat) : (suffixCode n).all observedForm = true := by
  rw [suffixCode_cases]
  split <;> decide +kernel

private theorem tape_observed (data : ByteArray) : (nativeCallCode data).all observedForm = true := by
  simp only [nativeCallCode, preparedCallCode, paddingCode, preparedLoopsCode, List.all_append, Bool.and_eq_true,
    block_observed, copy_observed, suffix_observed, true_and]
  all_goals decide +kernel

private theorem LoadedSteps.runObserved {base s out earlier ret}
    (run : LoadedSteps base (earlier ++ [ret]) s out)
    (stays : earlier.all notReturn = true) (returns : ret.op = .ret)
    (accesses : (earlier ++ [ret]).all observedForm = true) :
    ∃ events, runObserved base (earlier.length + 1) s = some (out, events) ∧
      events.map Event.instruction = earlier ++ [ret] := by
  induction earlier generalizing s with
  | nil =>
    cases run with
    | cons fetched ran done_ =>
      cases done_
      obtain ⟨a, aEq⟩ := access_defined ret s (by simpa using accesses)
      exact ⟨[Event.of ret s out a], by simp [Crypto.X86_64.SHA.runObserved, fetched, ran, aEq, returns], rfl⟩
  | cons i rest ih =>
    cases run with
    | cons fetched ran next =>
      rename_i mid
      have h : observedForm i = true ∧ (rest ++ [ret]).all observedForm = true := by
        simpa only [List.cons_append, List.all_cons, Bool.and_eq_true] using accesses
      have t : notReturn i = true ∧ rest.all notReturn = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using stays
      obtain ⟨a, aEq⟩ := access_defined i s h.1
      obtain ⟨tail, tailEq, tape⟩ := ih next t.2 h.2
      refine ⟨Event.of i s mid a :: tail, ?_, by simp [Event.of, tape]⟩
      have stepNoReturn : i.op ≠ .ret := of_decide_eq_true t.1
      change Crypto.X86_64.SHA.runObserved base ((rest.length + 1) + 1) s = _
      rw [Crypto.X86_64.SHA.runObserved]
      simp [fetched, ran, aEq, stepNoReturn, tailEq]

theorem native_observed_first_return_with_steps (base : Val) (s : Cpu) (data : ByteArray)
    (entry : NativeEntry base s data) :
    ∃ out events, runObserved base (nativeCallCode data).length s = some (out, events) ∧
      events.map Event.instruction = nativeCallCode data ∧ NativeResult s out data ∧
      LoadedSteps base (nativeCallCode data) s out ∧
      outputBytes out.mem (s.regs.get .rsi) = EthLib.Cryptography.Hash.Sha256.Spec.hash data := by
  obtain ⟨out,run,result⟩ := native_call base s data entry
  obtain ⟨earlier,ret,shape,stays,returns⟩ := native_tape_first_return data
  have good := tape_observed data
  rw [shape] at run good ⊢
  obtain ⟨events,ran,encoding⟩ := run.runObserved stays returns good
  refine ⟨out,events,by simpa using ran,encoding,result,run,?_⟩
  rw [result.digest, EthLib.Cryptography.Hash.Sha256.hash32_eq_spec data entry.limit]

theorem native_observed_first_return (base : Val) (s : Cpu) (data : ByteArray)
    (entry : NativeEntry base s data) :
    ∃ out events, runObserved base (nativeCallCode data).length s = some (out, events) ∧
      events.map Event.instruction = nativeCallCode data ∧ NativeResult s out data ∧
      outputBytes out.mem (s.regs.get .rsi) = EthLib.Cryptography.Hash.Sha256.Spec.hash data := by
  obtain ⟨out,events,ran,tape,result,_,digest⟩ := native_observed_first_return_with_steps base s data entry
  exact ⟨out,events,ran,tape,result,digest⟩

end Crypto.X86_64.SHA
