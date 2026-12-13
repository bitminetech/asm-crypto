import Proofs.Poly1305.X86AeadCode
import Proofs.ChaCha20.X86XorStandard
import Proofs.Poly1305.X86BlocksEqual
import Proofs.Poly1305.X86AeadTraceFragment
import Proofs.ChaCha20.X86XorEqual

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute streamSetup streamLength stream_setup_registers)

def callerObservation (label : CallLabel) (pc frame : Word) : List Event :=
  [(pc, callInstruction label, [writeWord (frame - 8#64)])]

structure BlockCallTrace (base : Word) (label : CallLabel) (frame key nonce : Word)
    (trace : List Event) : Prop where
  replay : ∃ authority s out,
    Crypto.ChaCha20.X86_64.BlockReplay (routineAddress base .chaCha20) authority s
      Crypto.ChaCha20.X86_64.blockPath trace.tail out ∧
    trace = callerObservation label (callPC base label) frame ++ trace.tail ∧
    Crypto.ChaCha20.X86_64.BlockEntry s ∧ s.rip = routineAddress base .chaCha20 ∧ s.regs.get .rsp = frame - 8#64 ∧
    Crypto.ChaCha20.X86_64.keyAddress s = key ∧ Crypto.ChaCha20.X86_64.counterAddress s = frame + 128#64 ∧
    Crypto.ChaCha20.X86_64.nonceAddress s = nonce ∧
    Crypto.ChaCha20.X86_64.outputAddress s = frame

theorem BlockCallTrace.public {base label frame key nonce left right}
    (a : BlockCallTrace base label frame key nonce left) (b : BlockCallTrace base label frame key nonce right) :
    left = right := by
  obtain ⟨_, s, outS, bodyS, headS, entryS, pcS, spS, keyS, ctrS, nonceS, dstS⟩ := a.replay
  obtain ⟨_, t, outT, bodyT, headT, entryT, pcT, spT, keyT, ctrT, nonceT, dstT⟩ := b.replay
  have same : Crypto.ChaCha20.X86_64.SameBlockAddresses s t :=
    ⟨pcS.trans pcT.symm, keyS.trans keyT.symm, ctrS.trans ctrT.symm, nonceS.trans nonceT.symm, dstS.trans dstT.symm, spS.trans spT.symm⟩
  have tail := bodyS.observed.symm.trans ((Crypto.ChaCha20.X86_64.block_public_trace same entryS entryT pcS).trans bodyT.observed)
  exact headS.trans ((congrArg (_ ++ ·) tail).trans headT.symm)

theorem BlockCallTrace.cost {base label frame key nonce trace}
    (a : BlockCallTrace base label frame key nonce trace) : trace.length ≤ 2000 := by
  obtain ⟨_, s, out, body, head, _⟩ := a.replay
  calc
    trace.length = 1 + trace.tail.length := by simpa only [callerObservation, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using congrArg List.length head
    _ ≤ 2000 := by rw [body.event_count]; decide +kernel

structure CipherCallTrace (base : Word) (label : CallLabel) (frame key nonce source target : Word)
    (n : Nat) (trace : List Event) : Prop where
  replay : ∃ authority s out, let ready := Crypto.ChaCha20.X86_64.xorBufferState s

    Crypto.ChaCha20.X86_64.LinkedReplay (routineAddress base .chaCha20) authority s
      (Crypto.ChaCha20.X86_64.xorWholePath s) trace.tail out ∧
    trace = callerObservation label (callPC base label) frame ++ trace.tail ∧
    Crypto.ChaCha20.X86_64.XorEntry ready ∧
    s.rip = Crypto.ChaCha20.atByte (routineAddress base .chaCha20) Crypto.ChaCha20.X86_64.xorOffset ∧
    s.regs.get .rsp = frame - 8#64 ∧ s.mem.readSize .q (s.regs.get .rsp) = resume base label ∧
    ready.regs.get .rdi = key ∧ ready.regs.get .rsi = nonce ∧ ready.regs.get .rcx = source ∧ ready.regs.get .r8 = target ∧
    ready.regs.get .r9 = BitVec.ofNat 64 n ∧ n < 2 ^ 64 ∧
    Crypto.ChaCha20.X86_64.xorCounterAddress s = frame + 128#64 ∧
    Crypto.ChaCha20.X86_64.xorCountAddress s = frame + 136#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem CipherCallTrace.public {base label frame key nonce src dst n left right}
    (a : CipherCallTrace base label frame key nonce src dst n left)
    (b : CipherCallTrace base label frame key nonce src dst n right) : left = right := by
  obtain ⟨_, s, outS, bodyS, headS, entryS, pcS, spS, linkS, keyS, nonceS, srcS, dstS, nS, _, cS, dS⟩ := a.replay
  obtain ⟨_, t, outT, bodyT, headT, entryT, pcT, spT, linkT, keyT, nonceT, srcT, dstT, nT, _, cT, dT⟩ := b.replay
  have stack (u : Cpu) : (Crypto.ChaCha20.X86_64.xorBufferState u).regs.get .rsp = u.regs.get .rsp := by
    simp (config := {decide := true}) only [Crypto.ChaCha20.X86_64.xorBufferState, Regs.get_set_ne]
  have same : Crypto.ChaCha20.X86_64.SameXorInputs (Crypto.ChaCha20.X86_64.xorBufferState s) (Crypto.ChaCha20.X86_64.xorBufferState t) :=
    ⟨congrArg (· + 11#64) (pcS.trans pcT.symm), (stack s).trans ((spS.trans spT.symm).trans (stack t).symm),
      keyS.trans keyT.symm, nonceS.trans nonceT.symm, srcS.trans srcT.symm, dstS.trans dstT.symm, nS.trans nT.symm,
      by change s.mem.readSize .q _ = t.mem.readSize .q _; rw [stack, stack, linkS, linkT]⟩
  have pc : (Crypto.ChaCha20.X86_64.xorBufferState s).rip =
      Crypto.ChaCha20.atByte (routineAddress base .chaCha20) Crypto.ChaCha20.X86_64.xorBodyOffset := by
    change s.rip + 11#64 = _
    rw [pcS]
    exact Crypto.ChaCha20.atByte_add _ _ 11
  have paths : Crypto.ChaCha20.X86_64.observations (Crypto.ChaCha20.X86_64.xorWholePath s) s =
      Crypto.ChaCha20.X86_64.observations (Crypto.ChaCha20.X86_64.xorWholePath t) t := by
    simp only [Crypto.ChaCha20.X86_64.xorWholePath, Crypto.ChaCha20.X86_64.observations_append,
      Crypto.ChaCha20.X86_64.xor_prefix_effect s (show s.ms = none from entryS.live),
      Crypto.ChaCha20.X86_64.xor_prefix_effect t (show t.ms = none from entryT.live),
      Crypto.ChaCha20.X86_64.xor_prefix_events s (show s.ms = none from entryS.live),
      Crypto.ChaCha20.X86_64.xor_prefix_events t (show t.ms = none from entryT.live),
      Crypto.ChaCha20.X86_64.xorPrefixEvents, pcS, pcT, cS, cT, dS, dT,
      Crypto.ChaCha20.X86_64.xor_public_trace same entryS entryT pc]
  have tail := bodyS.observed.symm.trans (paths.trans bodyT.observed)
  exact headS.trans ((congrArg (_ ++ ·) tail).trans headT.symm)

private theorem linked_count {base authority s t ops events}
    (run : Crypto.ChaCha20.X86_64.LinkedReplay base authority s ops events t) : events.length = ops.length := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ _ ih => exact congrArg (· + 1) ih

set_option maxRecDepth 8192 in
theorem CipherCallTrace.cost {base label frame key nonce src dst n trace}
    (a : CipherCallTrace base label frame key nonce src dst n trace) :
    trace.length ≤ 29 + 2000 * ((n + 63) / 64) := by
  obtain ⟨_, s, out, body, head, entry, _, _, _, _, _, _, _, count, fits, _, _⟩ := a.replay
  have bound := Crypto.ChaCha20.X86_64.xor_path_bound (Crypto.ChaCha20.X86_64.xorBufferState s)
  have nEq : streamLength (streamSetup (Crypto.ChaCha20.X86_64.xorBufferState s)) = n := by
    obtain ⟨_, _, _, _, _, _, _, size⟩ := stream_setup_registers (Crypto.ChaCha20.X86_64.xorBufferState s) entry.live
    rw [size, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  rw [nEq] at bound
  have step : Crypto.ChaCha20.X86_64.blockPath.length + 399 ≤ 2000 := by decide +kernel
  have bigger := Nat.mul_le_mul_right ((n + 63) / 64) step
  calc
    trace.length = 1 + trace.tail.length := by simpa only [callerObservation, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using congrArg List.length head
    _ ≤ _ := by
      rw [linked_count body, Crypto.ChaCha20.X86_64.xorWholePath, List.length_append,
          show Crypto.ChaCha20.X86_64.xorPrefix.length = 4 from rfl]
      omega

theorem Replay.execution {bytes base authority s t ops events}
    (run : Replay bytes base authority s ops events t) : t = execute ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ ih => simpa only [execute, List.foldl_cons] using ih

structure AbsorbCallTrace (base : Word) (label : CallLabel) (frame state source : Word)
    (n : Nat) (trace : List Event) : Prop where
  replay : ∃ authority s out,
    BlocksReplay (routineAddress base .absorb) authority s (blocksPath (inputCount s)) trace.tail out ∧
    trace = callerObservation label (callPC base label) frame ++ trace.tail ∧
    BlocksEntry s true ∧ s.rip = routineAddress base .absorb ∧ s.regs.get .rsp = frame - 8#64 ∧
    s.regs.get .rdi = state ∧ s.regs.get .rsi = source ∧ s.regs.get .rdx = frame ∧ inputCount s = n

theorem AbsorbCallTrace.public {base label frame state source n left right}
    (a : AbsorbCallTrace base label frame state source n left) (b : AbsorbCallTrace base label frame state source n right) :
    left = right := by
  obtain ⟨_, s, outS, bodyS, headS, entryS, pcS, spS, stateS, srcS, ctrlS, nS⟩ := a.replay
  obtain ⟨_, t, outT, bodyT, headT, entryT, pcT, spT, stateT, srcT, ctrlT, nT⟩ := b.replay
  have same : SameBlocks s t := ⟨⟨pcS.trans pcT.symm, spS.trans spT.symm, stateS.trans stateT.symm,
    srcS.trans srcT.symm⟩, ctrlS.trans ctrlT.symm, nS.trans nT.symm⟩
  have tail := blocks_public entryS entryT same (bodyS.execution ▸ bodyS) (bodyT.execution ▸ bodyT)
  exact headS.trans ((congrArg (_ ++ ·) tail).trans headT.symm)

theorem AbsorbCallTrace.cost {base label frame state source n trace}
    (a : AbsorbCallTrace base label frame state source n trace) : trace.length ≤ 160 * n + 31 := by
  obtain ⟨_, s, out, body, head, entry, pc, stack, dst, src, _, nEq⟩ := a.replay
  have bound := blocks_path_length s
  change (blocksPath (inputCount s)).length ≤ 160 * inputCount s + 30 at bound
  rw [nEq] at bound
  calc
    trace.length = 1 + trace.tail.length := by
      simpa only [callerObservation, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using congrArg List.length head
    _ ≤ _ := by rw [body.event_count, nEq]; omega

structure LeafCallTrace (img : LeafImage) (base : Word) (label : CallLabel)
    (routine : CallRoutine) (frame source target : Word) (trace : List Event) : Prop where
  replay : ∃ authority s out,
    Replay img.bytes (routineAddress base routine) authority s img.code trace.tail out ∧
    trace = callerObservation label (callPC base label) frame ++ trace.tail ∧
    s.rip = routineAddress base routine ∧ img.source s = source ∧ img.target s = target ∧ linkPtr s = frame - 8#64

theorem LeafCallTrace.public {img base label routine frame source target left right}
    (a : LeafCallTrace img base label routine frame source target left)
    (b : LeafCallTrace img base label routine frame source target right)
    (body_public : ∀ {authA authB s t outS outT e f},
      Replay img.bytes (routineAddress base routine) authA s img.code e outS →
      Replay img.bytes (routineAddress base routine) authB t img.code f outT →
      SameLeafAddresses img s t → e = f) : left = right := by
  obtain ⟨_, s, outS, bodyS, headS, pcS, srcS, dstS, spS⟩ := a.replay
  obtain ⟨_, t, outT, bodyT, headT, pcT, srcT, dstT, spT⟩ := b.replay
  have tail := body_public bodyS bodyT ⟨pcS.trans pcT.symm, srcS.trans srcT.symm, dstS.trans dstT.symm, spS.trans spT.symm⟩
  exact headS.trans ((congrArg (_ ++ ·) tail).trans headT.symm)

theorem LeafCallTrace.cost {img base label routine frame source target trace}
    (a : LeafCallTrace img base label routine frame source target trace) : trace.length = 1 + img.code.length := by
  obtain ⟨_, _, _, body, head, _⟩ := a.replay
  calc
    trace.length = 1 + trace.tail.length := by
      simpa only [callerObservation, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using congrArg List.length head
    _ = _ := by rw [body.event_count]


end Crypto.Poly1305.X86_64
