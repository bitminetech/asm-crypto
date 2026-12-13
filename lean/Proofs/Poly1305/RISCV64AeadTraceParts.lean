import Proofs.Poly1305.RISCV64AeadCode
import Proofs.Poly1305.RISCV64BlocksEqual
import Proofs.Poly1305.RISCV64EmitEqual
import Proofs.Poly1305.RISCV64AeadTraceFragment
import Proofs.ChaCha20.RISCV64XorStandard

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access)

structure BlockCallTrace (base : Word) (label : CallLabel) (frame key nonce : Word)
    (trace : List (List Access)) : Prop where
  replay : ∃ s out,
    Crypto.ChaCha20.RISCV64.BlockReplay (routineAddress base .chaCha20) s
      Crypto.ChaCha20.RISCV64.blockPath trace.tail out ∧
    trace = [.fetch (callPC base label) 4] :: trace.tail ∧
    s.pc = routineAddress base .chaCha20 ∧ s.reg 1#5 = resume base label ∧ s.reg 2#5 = frame ∧
    Crypto.ChaCha20.RISCV64.key s = key ∧
    s.reg Crypto.ChaCha20.RISCV64.counterReg = frame + 128#64 ∧ Crypto.ChaCha20.RISCV64.nonce s = nonce ∧
    Crypto.ChaCha20.RISCV64.destination s = frame

theorem BlockCallTrace.public {base label frame key nonce left right}
    (a : BlockCallTrace base label frame key nonce left) (b : BlockCallTrace base label frame key nonce right) :
    left = right := by
  obtain ⟨s, outS, bodyS, headS, pcS, linkS, spS, keyS, ctrS, nonceS, dstS⟩ := a.replay
  obtain ⟨t, outT, bodyT, headT, pcT, linkT, spT, keyT, ctrT, nonceT, dstT⟩ := b.replay
  have same : Crypto.ChaCha20.RISCV64.SameBlockAddresses s t :=
    ⟨pcS.trans pcT.symm, (linkS.trans linkT.symm), spS.trans spT.symm,
      keyS.trans keyT.symm, ctrS.trans ctrT.symm, nonceS.trans nonceT.symm, dstS.trans dstT.symm⟩
  exact headS.trans ((congrArg (List.cons _) (bodyS.observed.symm.trans
    ((Crypto.ChaCha20.RISCV64.block_public_trace same).trans bodyT.observed))).trans headT.symm)

theorem BlockCallTrace.cost {base label frame key nonce trace}
    (a : BlockCallTrace base label frame key nonce trace) : trace.length ≤ 2000 := by
  obtain ⟨s, out, body, head, _⟩ := a.replay
  calc
    trace.length = 1 + trace.tail.length := by simpa only [List.length_cons, Nat.add_comm] using congrArg List.length head
    _ ≤ 2000 := by rw [body.event_count]; decide +kernel

open Crypto.ChaCha20.RISCV64
  (xorBufferState xorCounterAddress xorCountAddress xorWholePath xor_whole_trace xorPrefix xorOffset XorEntry)

structure CipherCallTrace (base : Word) (label : CallLabel) (frame key nonce src dst : Word)
    (n : Nat) (trace : List (List Access)) : Prop where
  replay : ∃ raw out,
    let s := xorBufferState raw
    Crypto.ChaCha20.RISCV64.LinkedExecution (routineAddress base .chaCha20) raw
      (xorWholePath raw) trace.tail out ∧
    trace = [.fetch (callPC base label) 4] :: trace.tail ∧ XorEntry s ∧
    raw.pc = routineAddress base .chaCha20 + BitVec.ofNat 64 xorOffset ∧
    xorCounterAddress raw = frame + 128#64 ∧ xorCountAddress raw = frame + 136#64 ∧
    (routineAddress base .chaCha20).toNat % 2 = 0 ∧
    s.reg 1#5 = resume base label ∧ s.reg 2#5 = frame ∧
    s.reg 10#5 = key ∧ s.reg 11#5 = nonce ∧ s.reg 13#5 = src ∧
    s.reg 14#5 = dst ∧ s.reg 15#5 = BitVec.ofNat 64 n ∧ n < 2 ^ 64

private theorem linked_observed {base s t ops events}
    (run : Crypto.ChaCha20.RISCV64.LinkedExecution base s ops events t) :
    events = Crypto.ChaCha20.RISCV64.observations ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ ih => simp only [Crypto.ChaCha20.RISCV64.observations, ih]

theorem CipherCallTrace.public {base label frame key nonce src dst n left right}
    (a : CipherCallTrace base label frame key nonce src dst n left)
    (b : CipherCallTrace base label frame key nonce src dst n right) : left = right := by
  obtain ⟨s, outS, bodyS, headS, entryS, pcS, ctrS, countS, align, linkS, spS, keyS, nonceS, srcS, dstS, nS, _⟩ := a.replay
  obtain ⟨t, outT, bodyT, headT, entryT, pcT, ctrT, countT, _, linkT, spT, keyT, nonceT, srcT, dstT, nT, _⟩ := b.replay
  have pc := pcS.trans pcT.symm
  have same : Crypto.ChaCha20.RISCV64.SameXorBuffers s t :=
    ⟨pc, ctrS.trans ctrT.symm, countS.trans countT.symm,
     ⟨congrArg (· + 10#64) pc, spS.trans spT.symm, keyS.trans keyT.symm,
      nonceS.trans nonceT.symm, srcS.trans srcT.symm, dstS.trans dstT.symm, nS.trans nT.symm, linkS.trans linkT.symm⟩⟩
  have atBody : (xorBufferState s).pc = Crypto.ChaCha20.atByte (routineAddress base .chaCha20) (xorOffset + 10) := by
    change s.pc + 10#64 = _
    rw [pcS]
    exact Crypto.ChaCha20.atByte_add _ _ _
  have agree := xor_whole_trace same entryS entryT atBody align
  exact headS.trans ((congrArg (List.cons _) ((linked_observed bodyS).trans
    (agree.trans (linked_observed bodyT).symm))).trans headT.symm)

theorem CipherCallTrace.cost {base label frame key nonce src dst n trace}
    (a : CipherCallTrace base label frame key nonce src dst n trace) :
    trace.length ≤ 46 + 1901 * ((n + 63) / 64) := by
  obtain ⟨raw, out, body, head, entry, pc, ctr, countAddr, align, link, sp, keyEq, nonceEq, srcEq, dstEq, count, fits⟩ := a.replay
  have bound := Crypto.ChaCha20.RISCV64.xor_path_bound (xorBufferState raw)
  rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at bound
  calc
    trace.length = 1 + trace.tail.length := by simpa only [List.length_cons, Nat.add_comm] using congrArg List.length head
    _ ≤ _ := by rw [body.event_count, xorWholePath, List.length_append]; change 1 + (4 + _) ≤ _; omega

structure AbsorbCallTrace (base : Word) (label : CallLabel) (frame state source : Word)
    (n : Nat) (trace : List (List Access)) : Prop where
  replay : ∃ s out,
    BlocksEntry s true ∧
    BlocksReplay (routineAddress base .absorb) s (blocksPath (blocksInputCount s)) trace.tail out ∧
    trace = [.fetch (callPC base label) 4] :: trace.tail ∧
    s.pc = routineAddress base .absorb ∧ s.reg 1#5 = resume base label ∧ s.reg 2#5 = frame ∧
    s.reg 10#5 = state ∧ s.reg 11#5 = source ∧ s.reg 12#5 = frame ∧ blocksCountWord s = BitVec.ofNat 64 n ∧ n < 2 ^ 64

theorem AbsorbCallTrace.public {base label frame state source n left right}
    (a : AbsorbCallTrace base label frame state source n left) (b : AbsorbCallTrace base label frame state source n right) :
    left = right := by
  obtain ⟨s, outS, entryS, bodyS, headS, pcS, linkS, spS, stateS, srcS, ctrlS, noS, fitsS⟩ := a.replay
  obtain ⟨t, outT, entryT, bodyT, headT, pcT, linkT, spT, stateT, srcT, ctrlT, noT, fitsT⟩ := b.replay
  have same := blockPublic_entry s t (pcS.trans pcT.symm) (spS.trans spT.symm)
    (stateS.trans stateT.symm) (srcS.trans srcT.symm) (ctrlS.trans ctrlT.symm) (linkS.trans linkT.symm)
  have tail := blocks_public entryS entryT same (noS.trans noT.symm) (bodyS.execution ▸ bodyS) (bodyT.execution ▸ bodyT)
  exact headS.trans ((congrArg (List.cons _) tail).trans headT.symm)

theorem AbsorbCallTrace.cost {base label frame state source n trace}
    (a : AbsorbCallTrace base label frame state source n trace) : trace.length ≤ 160 * n + 18 := by
  obtain ⟨s, out, _, body, head, pc, link, sp, stateEq, srcEq, _, count, fits⟩ := a.replay
  have bound := blocks_path_length s
  change (blocksPath (blocksInputCount s)).length ≤ 160 * blocksInputCount s + 17 at bound
  have size : blocksInputCount s = n := by
    rw [blocksInputCount, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  rw [size] at bound
  have cost := body.event_count
  rw [size] at cost
  calc
    trace.length = 1 + trace.tail.length := by simpa only [List.length_cons, Nat.add_comm] using congrArg List.length head
    _ ≤ _ := by rw [cost]; omega

structure LeafCallTrace (ops : List Op) (base : Word) (label : CallLabel)
    (routine : CallRoutine) (inputs : List (Reg × Word)) (trace : List (List Access)) : Prop where
  head : trace = [.fetch (callPC base label) 4] :: trace.tail
  leaf : FragmentTrace ops (routineAddress base routine) ((1#5, resume base label) :: inputs) trace.tail

theorem LeafCallTrace.public {ops base label routine inputs left right}
    (a : LeafCallTrace ops base label routine inputs left) (b : LeafCallTrace ops base label routine inputs right)
    (checked : (publicPath ops (((1#5, resume base label) :: inputs).map Prod.fst)).isSome = true) :
    left = right :=
  a.head.trans ((congrArg (List.cons _) (a.leaf.public b.leaf checked)).trans b.head.symm)

theorem LeafCallTrace.cost {ops base label routine inputs trace} (a : LeafCallTrace ops base label routine inputs trace) :
    trace.length = 1 + ops.length := by
  calc
    trace.length = 1 + trace.tail.length := by simpa only [List.length_cons, Nat.add_comm] using congrArg List.length a.head
    _ = _ := by rw [a.leaf.cost]


end Crypto.Poly1305.RISCV64
