import Proofs.AES128CTR.ARM64SubWord
import Proofs.AES128CTR.ARM64SboxNative
import Proofs.AES128CTR.ARM64BitsliceTrace
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine stepEvents)

def subWordTransposeStart (inverse : Bool) : Nat := if inverse then 0x74 else 0x60
def subWordTransposeMode (inverse : Bool) : BitVec 16 := if inverse then 1 else 0
def subWordTransposeDisp (inverse : Bool) : BitVec 64 := if inverse then 0x234 else 0x248

theorem subword_transpose_replay_bound (inverse : Bool) :
    let start := subWordTransposeStart inverse
    let disp := subWordTransposeDisp inverse
    checkStraightLine (routineImage expandInstructions) start (subWordArguments (subWordTransposeMode inverse)) = true ∧
      CtrRoutine.expand.decode (start + 8) = some (.bl disp) ∧
      BitVec.ofNat 64 CtrRoutine.expand.offset + (BitVec.ofNat 64 (start + 8) + disp) =
        BitVec.ofNat 64 CtrRoutine.bitslice.offset := by cases inverse <;> decide +kernel

theorem subword_sbox_replay_bound :
    checkStraightLine (routineImage expandInstructions) 0x6c [subWordSboxArgument] = true ∧
      CtrRoutine.expand.decode 0x70 = some (.bl 0x580#64) ∧
      BitVec.ofNat 64 CtrRoutine.expand.offset + (0x70#64 + 0x580#64) = BitVec.ofNat 64 CtrRoutine.sbox.offset := by
  decide +kernel

private theorem subword_sbox_setup (s : Arm64.State) :
    let ready := runDecoded [subWordSboxArgument] s
    ready.pc = s.pc + 4#64 ∧ ready.status = s.status := ⟨rfl, rfl⟩

attribute [local irreducible] runDecoded executeBitslice executeSbox subWordBitslice subWordSubstitute

def subwordTransposeEntry (s : Arm64.State) (inverse : Bool) :=
  subWordBitsliceEntry s (subWordTransposeMode inverse) (subWordTransposeDisp inverse)

private def subwordTransposeArgs (s : Arm64.State) (inverse : Bool) :=
  preparedCallEvents (subWordArguments (subWordTransposeMode inverse)) (subWordTransposeDisp inverse) s

private def subwordTransposeEvents (s : Arm64.State) (inverse : Bool) :=
  subwordTransposeArgs s inverse ++ bitsliceEvents (subwordTransposeEntry s inverse)

private def subwordSboxArgs (s : Arm64.State) := preparedCallEvents [subWordSboxArgument] 0x580#64 s

private def subwordSboxEvents (s : Arm64.State) := subwordSboxArgs s ++ sboxEvents (subWordSboxEntry s)

def subwordEvents (s : Arm64.State) : List InstructionObservation :=
  (subwordTransposeEvents s false ++ subwordSboxEvents (subWordForward s)) ++ subwordTransposeEvents (subWordMiddle s) true

def subwordBudget : Nat := 163 + (2 + sboxBudget) + 163

theorem subword_event_count (s : Arm64.State) : (subwordEvents s).length = subwordBudget := by
  simp only [subwordEvents, subwordTransposeEvents, subwordTransposeArgs, subwordSboxEvents, subwordSboxArgs,
    preparedCallEvents, List.length_append, List.length_singleton, decodedEvents_length, bitslice_event_count, sbox_event_count]
  rfl

theorem subword_transpose_call (base : BitVec 64) (s : Arm64.State) (inverse : Bool)
    (pc : s.pc = CtrRoutine.expand.address base + BitVec.ofNat 64 (subWordTransposeStart inverse))
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    let entry := subwordTransposeEntry s inverse
    CtrNativeRun base s (subwordTransposeArgs s inverse) entry ∧ entry.pc = CtrRoutine.bitslice.address base := by
  let mode := subWordTransposeMode inverse
  let disp := subWordTransposeDisp inverse
  let ready := runDecoded (subWordArguments mode) s
  obtain ⟨_, _, _, _, beforeLive, cursor, _⟩ := subword_arguments_effect s mode
  have atCall : ready.pc = CtrRoutine.expand.address base + BitVec.ofNat 64 (subWordTransposeStart inverse + 8) := by
    rw [cursor, pc, BitVec.add_assoc, BitVec.ofNat_add]
  have fit : ∀ n : Bool, subWordTransposeStart n + 8 < 2 ^ 64 := by decide +kernel
  obtain ⟨prep, enteredPC, _⟩ :=
    native_observed_call (caller := .expand) (callee := .bitslice) (d := disp)
      (subword_transpose_replay_bound inverse).1 pc atCall loaded (beforeLive.trans live) (fit inverse)
      (subword_transpose_replay_bound inverse).2.1 (subword_transpose_replay_bound inverse).2.2
  exact ⟨prep, enteredPC⟩

private theorem subword_transpose_writes (s : Arm64.State) (inverse : Bool)
    (access : SubWordBitsliceAccess s (subWordTransposeMode inverse) (subWordTransposeDisp inverse)) :
    ∀ i : Fin 8, (subwordTransposeEntry s inverse).mem.canWrite
      (bitsliceBuffer (subwordTransposeEntry s inverse) + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  obtain ⟨buffer, _, mem, _⟩ := subword_bitslice_entry s (subWordTransposeMode inverse) (subWordTransposeDisp inverse)
  intro i
  unfold subwordTransposeEntry
  rw [buffer, mem]
  exact access.writes i

theorem subword_bitslice_observed (base : BitVec 64) (s : Arm64.State) (inverse : Bool)
    (access : SubWordBitsliceAccess s (subWordTransposeMode inverse) (subWordTransposeDisp inverse))
    (pc : s.pc = CtrRoutine.expand.address base + BitVec.ofNat 64 (subWordTransposeStart inverse))
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (subwordTransposeEvents s inverse) (subWordBitslice s (subWordTransposeMode inverse) (subWordTransposeDisp inverse)) := by
  obtain ⟨prep, enteredPC⟩ := subword_transpose_call base s inverse pc live loaded
  have transform := bitslice_native_observed base _ access.reads.toBitsliceReads (subword_transpose_writes s inverse access)
    enteredPC prep.done_running (prep.keeps_code loaded)
  unfold subWordBitslice
  exact prep.append transform

theorem subword_sbox_call (base : BitVec 64) (s : Arm64.State)
    (pc : s.pc = CtrRoutine.expand.address base + 0x6c#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (subwordSboxArgs s) (subWordSboxEntry s) ∧ (subWordSboxEntry s).pc = CtrRoutine.sbox.address base := by
  obtain ⟨cursor, status⟩ := subword_sbox_setup s
  have atCall : (runDecoded [subWordSboxArgument] s).pc = CtrRoutine.expand.address base + 0x70#64 := by
    rw [cursor, pc, BitVec.add_assoc]
    rfl
  obtain ⟨prepared, arrival, _⟩ :=
    native_observed_call (caller := .expand) (callee := .sbox) (d := 0x580#64)
      subword_sbox_replay_bound.1 pc atCall loaded (status.trans live) (by decide)
      subword_sbox_replay_bound.2.1 subword_sbox_replay_bound.2.2
  exact ⟨prepared, arrival⟩

theorem subword_sbox_observed (base : BitVec 64) (s : Arm64.State) (access : SboxAccess (subWordSboxEntry s))
    (pc : s.pc = CtrRoutine.expand.address base + 0x6c#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) : CtrNativeRun base s (subwordSboxEvents s) (subWordSubstitute s) := by
  obtain ⟨prepared, arrival⟩ := subword_sbox_call base s pc live loaded
  have executed := sbox_native_observed base _ access arrival prepared.done_running (prepared.keeps_code loaded)
  unfold subWordSubstitute
  exact prepared.append executed

theorem subword_native_observed (base : BitVec 64) (s : Arm64.State) (access : SubWordAccess s)
    (pc : s.pc = CtrRoutine.expand.address base + 0x60#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (subwordEvents s) (executeSubWord s) := by
  let bits := subWordForward s
  let sub := subWordMiddle s
  have forward := subword_bitslice_observed base s false access.forward pc live loaded
  obtain ⟨_, _, bitStatus, bitPC, _⟩ := subword_bitslice_effect s 0 0x248#64 access.forward
  have atSub : bits.pc = CtrRoutine.expand.address base + 0x6c#64 := by
    change (subWordBitslice s 0 0x248#64).pc = _
    rw [bitPC, pc, BitVec.add_assoc]
    rfl
  have sbox := subword_sbox_observed base bits access.middle atSub (bitStatus.trans live)
    (forward.keeps_code loaded)
  obtain ⟨_, _, subStatus, subPC, _⟩ := subword_sbox_effect bits access.middle
  have path := forward.append sbox
  have atInverse : sub.pc = CtrRoutine.expand.address base + 0x74#64 := by
    change (subWordSubstitute bits).pc = _
    rw [subPC, atSub, BitVec.add_assoc]
    rfl
  have inverse := subword_bitslice_observed base sub true access.inverse atInverse
    (subStatus.trans (bitStatus.trans live)) (path.keeps_code loaded)
  exact path.append inverse

theorem subword_native_replay (base : BitVec 64) (s : Arm64.State) (access : SubWordAccess s)
    (pc : s.pc = CtrRoutine.expand.address base + 0x60#64) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (executeSubWord s) :=
  ⟨subwordEvents s, subword_native_observed base s access pc live loaded⟩

set_option maxRecDepth 8192 in
private theorem subword_transpose_public {base : BitVec 64} {s t : Arm64.State} (inverse : Bool)
    (same : PublicRegisters [] s t) (pc : s.pc = CtrRoutine.expand.address base + BitVec.ofNat 64 (subWordTransposeStart inverse))
    (accessS : SubWordBitsliceAccess s (subWordTransposeMode inverse) (subWordTransposeDisp inverse))
    (accessT : SubWordBitsliceAccess t (subWordTransposeMode inverse) (subWordTransposeDisp inverse))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : subwordTransposeEvents s inverse = subwordTransposeEvents t inverse := by
  let mode := subWordTransposeMode inverse
  let disp := subWordTransposeDisp inverse
  obtain ⟨callS, atS⟩ := subword_transpose_call base s inverse pc liveS codeS
  obtain ⟨callT, atT⟩ := subword_transpose_call base t inverse (same.pc.symm.trans pc) liveT codeT
  have argEvents (u : Arm64.State) : decodedEvents (subWordArguments mode) u = stepEvents u.pc u.sp [[], []] := rfl
  have setup : decodedEvents (subWordArguments mode) s = decodedEvents (subWordArguments mode) t := by
    rw [argEvents, argEvents, same.pc, same.stack]
  obtain ⟨_, _, _, spS, _, pcS, _⟩ := subword_arguments_effect s mode
  obtain ⟨_, _, _, spT, _, pcT, _⟩ := subword_arguments_effect t mode
  have head := prepared_call_public disp setup (pcS.trans ((congrArg (· + 8#64) same.pc).trans pcT.symm))
    (spS.trans (same.stack.trans spT.symm))
  obtain ⟨bufferS, modeS, _, stackS, _, returnS, _⟩ := subword_bitslice_entry s mode disp
  obtain ⟨bufferT, modeT, _, stackT, _, returnT, _⟩ := subword_bitslice_entry t mode disp
  have args : PublicRegisters [0#5, 1#5, 30#5] (subwordTransposeEntry s inverse) (subwordTransposeEntry t inverse) := by
    refine ⟨atS.trans atT.symm, stackS.trans (same.stack.trans stackT.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact bufferS.trans ((congrArg (· + 176#64) same.stack).trans bufferT.symm)
    · exact modeS.trans ((congrArg (fun p => p + 4#64 + subWordDirectionDisplacement mode) same.pc).trans modeT.symm)
    · exact returnS.trans ((congrArg (· + 12#64) same.pc).trans returnT.symm)
  have body := bitslice_public_trace args atS accessS.reads.toBitsliceReads accessT.reads.toBitsliceReads
    (accessS.reads.value.trans accessT.reads.value.symm) (subword_transpose_writes s inverse accessS)
    (subword_transpose_writes t inverse accessT) callS.done_running callT.done_running (callS.keeps_code codeS) (callT.keeps_code codeT)
  exact congrArg₂ List.append head body

set_option maxRecDepth 8192 in
private theorem subword_sbox_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters [] s t) (pc : s.pc = CtrRoutine.expand.address base + 0x6c#64)
    (accessS : SboxAccess (subWordSboxEntry s)) (accessT : SboxAccess (subWordSboxEntry t))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : subwordSboxEvents s = subwordSboxEvents t := by
  obtain ⟨callS, atS⟩ := subword_sbox_call base s pc liveS codeS
  obtain ⟨callT, atT⟩ := subword_sbox_call base t (same.pc.symm.trans pc) liveT codeT
  have args (u : Arm64.State) : decodedEvents [subWordSboxArgument] u = stepEvents u.pc u.sp [[]] := rfl
  have setup : decodedEvents [subWordSboxArgument] s = decodedEvents [subWordSboxArgument] t := by rw [args, args, same.pc, same.stack]
  have stack (u : Arm64.State) : (runDecoded [subWordSboxArgument] u).sp = u.sp := by
    simp only [runDecoded]
    rfl
  have head := prepared_call_public 0x580#64 setup ((subword_sbox_setup s).1.trans
    ((congrArg (· + 4#64) same.pc).trans (subword_sbox_setup t).1.symm)) ((stack s).trans (same.stack.trans (stack t).symm))
  obtain ⟨bufferS, _, stackS, _, linkS, _⟩ := subword_sbox_entry_effect s
  obtain ⟨bufferT, _, stackT, _, linkT, _⟩ := subword_sbox_entry_effect t
  have publicArgs : PublicRegisters [0#5, 30#5] (subWordSboxEntry s) (subWordSboxEntry t) := by
    refine ⟨atS.trans atT.symm, stackS.trans (same.stack.trans stackT.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact bufferS.trans ((congrArg (· + 176#64) same.stack).trans bufferT.symm)
    · exact linkS.trans ((congrArg (· + 8#64) same.pc).trans linkT.symm)
  have body := sbox_public_trace base _ _ accessS accessT publicArgs atS callS.done_running callT.done_running
    (callS.keeps_code codeS) (callT.keeps_code codeT)
  exact congrArg₂ List.append head body

set_option maxRecDepth 8192 in
theorem subword_public_trace {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters [] s t) (pc : s.pc = CtrRoutine.expand.address base + 0x60#64)
    (accessS : SubWordAccess s) (accessT : SubWordAccess t) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : subwordEvents s = subwordEvents t := by
  let bitsS := subWordForward s
  let bitsT := subWordForward t
  let subS := subWordMiddle s
  let subT := subWordMiddle t
  have head := subword_transpose_public false same pc accessS.forward accessT.forward liveS liveT codeS codeT
  have forwardS := subword_bitslice_observed base s false accessS.forward pc liveS codeS
  have forwardT := subword_bitslice_observed base t false accessT.forward (same.pc.symm.trans pc) liveT codeT
  obtain ⟨_, spS, _, pcS, _⟩ := subword_bitslice_effect s 0 0x248#64 accessS.forward
  obtain ⟨_, spT, _, pcT, _⟩ := subword_bitslice_effect t 0 0x248#64 accessT.forward
  have firstPC : bitsS.pc = CtrRoutine.expand.address base + 0x6c#64 := by
    change (subWordBitslice s 0 0x248#64).pc = _
    rw [pcS, pc, BitVec.add_assoc]; rfl
  have before : PublicRegisters [] bitsS bitsT :=
    ⟨pcS.trans ((congrArg (· + 12#64) same.pc).trans pcT.symm), spS.trans (same.stack.trans spT.symm), by simp⟩
  have beforeS := forwardS.keeps_code codeS
  have beforeT := forwardT.keeps_code codeT
  have middle := subword_sbox_public before firstPC accessS.middle accessT.middle
    forwardS.done_running forwardT.done_running beforeS beforeT
  have middleS := subword_sbox_observed base bitsS accessS.middle firstPC forwardS.done_running beforeS
  have middleT := subword_sbox_observed base bitsT accessT.middle (before.pc.symm.trans firstPC) forwardT.done_running beforeT
  obtain ⟨_, stackS, _, cursorS, _⟩ := subword_sbox_effect bitsS accessS.middle
  obtain ⟨_, stackT, _, cursorT, _⟩ := subword_sbox_effect bitsT accessT.middle
  have secondPC : subS.pc = CtrRoutine.expand.address base + 0x74#64 := by
    change (subWordSubstitute bitsS).pc = _
    rw [cursorS, firstPC, BitVec.add_assoc]; rfl
  have after : PublicRegisters [] subS subT := ⟨cursorS.trans ((congrArg (· + 8#64) before.pc).trans cursorT.symm),
    stackS.trans (before.stack.trans stackT.symm), by simp⟩
  have tail := subword_transpose_public true after secondPC accessS.inverse accessT.inverse middleS.done_running middleT.done_running
    (middleS.keeps_code beforeS) (middleT.keeps_code beforeT)
  exact congrArg₂ List.append (congrArg₂ List.append head middle) tail

end Crypto.AES128CTR.ARM64
