import Proofs.Ed25519PublicKey.X86PointNeutralTrace
import Proofs.Ed25519PublicKey.X86PointMulTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)
open Crypto.Poly1305.X86_64 (caller_enter_execution enteredCaller callerStack move move_effect)

theorem mulSavedControl (s : Cpu) (live : s.ms = none) :
    (mulSaved s).rip = s.rip + 17#64 ∧ (mulSaved s).regs.get .rsp = callerStack s 392#64 ∧
      (mulSaved s).regs.get .rsi = s.regs.get .rsi ∧ (mulSaved s).regs.get .rdx = s.regs.get .rdx ∧
      (mulSaved s).ms = none := by
  rw [show mulSaved s = enteredCaller s 392#64 7 from caller_enter_execution s 392#64 7 live]
  simp (config := {decide := true}) [enteredCaller, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister,
    BitVec.add_assoc, Regs.get_set_same, Regs.get_set_ne, live]

theorem mulPointersControl (s : Cpu) (live : s.ms = none) :
    (run mulPointers s).rip = s.rip + 6#64 ∧ (run mulPointers s).regs.get .rsp = s.regs.get .rsp ∧
      (run mulPointers s).regs.get .rbp = s.regs.get .rsi ∧ (run mulPointers s).regs.get .rdx = s.regs.get .rdx ∧
      (run mulPointers s).ms = none := by
  let first := step (move .rbx .rdi) s
  have a := move_effect s .rbx .rdi live
  have ok : first.ms = none := (congrArg Cpu.ms a).trans live
  have b := move_effect first .rbp .rsi ok
  change let out := step (move .rbp .rsi) first
    out.rip = s.rip + 6#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbp = s.regs.get .rsi ∧
      out.regs.get .rdx = s.regs.get .rdx ∧ out.ms = none
  rw [b, show first = _ from a]
  simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc]

private theorem mulPointersEvents {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    observeScalarCode mulPointers s = observeScalarCode mulPointers t := by
  have a := congrArg Cpu.rip (move_effect s .rbx .rdi liveS)
  have b := congrArg Cpu.rip (move_effect t .rbx .rdi liveT)
  change ([(s.rip, move .rbx .rdi, []), ((step (move .rbx .rdi) s).rip, move .rbp .rsi, [])] : List Event) =
    [(t.rip, move .rbx .rdi, []), ((step (move .rbx .rdi) t).rip, move .rbp .rsi, [])]
  rw [a, b, pc]

private theorem indexTrace {s t : Cpu} (pc : s.rip = t.rip) :
    observeScalarCode mulIndexCode s = observeScalarCode mulIndexCode t := by
  change ([(s.rip, mulIndexCode[0]!, [])] : List Event) = [(t.rip, mulIndexCode[0]!, [])]
  rw [pc]

theorem entryFragment_count {windows base a b s t code}
    (placeS : PointMulAccess (imageBase windows base .pointMul) a s code)
    (placeT : PointMulAccess (imageBase windows base .pointMul) b t code)
    (same : observeScalarCode code s = observeScalarCode code t) :
    ∃ es, LinkedReplay windows base a s es (run code s) ∧ LinkedReplay windows base b t es (run code t) ∧ es.length = code.length :=
  ⟨_, LinkedReplay.fromScalar (routine := .pointMul) (fun _ => rfl) (scalarAccessTrace placeS),
    same.symm ▸ LinkedReplay.fromScalar (routine := .pointMul) (fun _ => rfl) (scalarAccessTrace placeT), (scalarAccessTrace placeS).event_count⟩

theorem entryFragment {windows base a b s t code}
    (placeS : PointMulAccess (imageBase windows base .pointMul) a s code)
    (placeT : PointMulAccess (imageBase windows base .pointMul) b t code)
    (same : observeScalarCode code s = observeScalarCode code t) :
    ∃ es, LinkedReplay windows base a s es (run code s) ∧ LinkedReplay windows base b t es (run code t) := by
  obtain ⟨es, ps, pt, _⟩ := entryFragment_count placeS placeT same
  exact ⟨es, ps, pt⟩

set_option maxRecDepth 8192 in
theorem pointMulEntry_linkedTracePublic_count {windows base a b s t}
    (ps : PointMulPlacement (imageBase windows base .pointMul) a s)
    (pt : PointMulPlacement (imageBase windows base .pointMul) b t)
    (entry : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (table : s.regs.get .rdx = t.regs.get .rdx) (liveS : s.ms = none) (liveT : t.ms = none) :
    ∃ es, LinkedReplay windows base a s es (mulEntered s) ∧ LinkedReplay windows base b t es (mulEntered t) ∧
      (mulEntered s).regs.get .rsp = (mulEntered t).regs.get .rsp ∧ es.length ≤ 128 := by
  obtain ⟨_, saveS, saveT, saveCount⟩ := entryFragment_count ps.save pt.save (callerEnter_tracePublic 392 7 entry sp liveS liveT)
  have ca := mulSavedControl s liveS
  have cb := mulSavedControl t liveT
  have savePC := ca.1.trans ((congrArg (· + 17#64) entry).trans cb.1.symm)
  have saveSP := ca.2.1.trans ((congrArg (fun p : Val => p - 48#64 - 392#64) sp).trans cb.2.1.symm)
  obtain ⟨_, readyS, readyT, readyCount⟩ := entryFragment_count ps.pointers pt.pointers
    (mulPointersEvents savePC ca.2.2.2.2 cb.2.2.2.2)
  have pa := mulPointersControl (mulSaved s) ca.2.2.2.2
  have pb := mulPointersControl (mulSaved t) cb.2.2.2.2
  have ptrPC : (mulPointerReady s).rip = (mulPointerReady t).rip :=
    pa.1.trans ((congrArg (· + 6#64) savePC).trans pb.1.symm)
  have ptrSP : (mulPointerReady s).regs.get .rsp = (mulPointerReady t).regs.get .rsp :=
    pa.2.1.trans (saveSP.trans pb.2.1.symm)
  have tablePtr : (mulPointerReady s).regs.get .rdx = (mulPointerReady t).regs.get .rdx :=
    pa.2.2.2.1.trans (ca.2.2.2.1.trans (table.trans (cb.2.2.2.1.symm.trans pb.2.2.2.1.symm)))
  obtain ⟨snapObs, snapPC, snapS, snapT, _, _, _, _, awakeS, awakeT⟩ :=
    snapshotWords_tracePublic .rdx 256 (by decide) ptrPC ptrSP tablePtr pa.2.2.2.2 pb.2.2.2.2 16
  obtain ⟨_, copiedS, copiedT, copiedCount⟩ := entryFragment_count ps.snapshot pt.snapshot snapObs
  have snapSP : (mulBaseSaved s).regs.get .rsp = (mulBaseSaved t).regs.get .rsp :=
    snapS.trans (ptrSP.trans snapT.symm)
  obtain ⟨obs, nextPC, nextS, nextT, doneS, doneT⟩ := neutralPrefix_tracePublic snapPC snapSP awakeS awakeT 16
  obtain ⟨_, neutralS, neutralT, neutralCount⟩ := entryFragment_count ps.neutral pt.neutral obs
  obtain ⟨_, indexS, indexT, indexCount⟩ := entryFragment_count ps.index pt.index (indexTrace nextPC)
  have outS := (mulIndex_effect (mulNeutral s) doneS).2.1
  have outT := (mulIndex_effect (mulNeutral t) doneT).2.1
  exact ⟨_, (((saveS.append readyS).append copiedS).append neutralS).append indexS,
    (((saveT.append readyT).append copiedT).append neutralT).append indexT,
    outS.trans (nextS.trans (snapSP.trans (nextT.symm.trans outT.symm))),
    by simp only [List.length_append, saveCount, readyCount, copiedCount, neutralCount, indexCount]; decide +kernel⟩

set_option maxRecDepth 8192 in
theorem pointMulEntry_linkedTracePublic {windows base a b s t}
    (ps : PointMulPlacement (imageBase windows base .pointMul) a s)
    (pt : PointMulPlacement (imageBase windows base .pointMul) b t)
    (entry : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (table : s.regs.get .rdx = t.regs.get .rdx) (liveS : s.ms = none) (liveT : t.ms = none) :
    ∃ es, LinkedReplay windows base a s es (mulEntered s) ∧ LinkedReplay windows base b t es (mulEntered t) ∧
      (mulEntered s).regs.get .rsp = (mulEntered t).regs.get .rsp := by
  obtain ⟨ev, ps', pt', st, _⟩ := pointMulEntry_linkedTracePublic_count ps pt entry sp table liveS liveT
  exact ⟨ev, ps', pt', st⟩

end Crypto.Ed25519.PublicKey.X86_64
