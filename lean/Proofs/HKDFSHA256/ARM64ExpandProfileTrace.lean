import Proofs.HKDFSHA256.ARM64ExpandProfileKey
import Proofs.HKDFSHA256.ARM64ExpandProfileBlockTrace
import Proofs.HKDFSHA256.ARM64ExpandPreflightTrace
import Proofs.HKDFSHA256.ARM64ExpandSeed

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.Reference
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256.ARM64
open Crypto.HMACSHA256.KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

structure ProfileInvocation (fast : Bool) (os : System) (base : Addr) where
  state : State
  buffers : ExpandBuffers
  prk : ByteList
  info : ByteList
  length : Nat
  authority : Authority
  caller : ProfileExpandCaller fast os base state.cpu buffers prk info length authority

def ProfileInvocation.Public {fast os base} (a b : ProfileInvocation fast os base) : Prop :=
  ExpandPublic a.buffers b.buffers a.prk a.info b.prk b.info a.length b.length ∧
    a.state.cpu.sp = b.state.cpu.sp ∧ a.state.cpu.readReg64 .lr = b.state.cpu.readReg64 .lr

def ProfileInvocation.scope {fast os base} (a : ProfileInvocation fast os base) : BorrowScope :=
  expandBorrowScope fast os base a.buffers

abbrev ProfileInvocation.Path {fast os base} (a : ProfileInvocation fast os base) :=
  ProfileExpandPath fast os base a.authority a.scope

def ProfileInvocation.status {fast os base} (a : ProfileInvocation fast os base) :=
  expandStatus a.buffers a.prk a.info a.length

def ProfileInvocation.result {fast os base} (a : ProfileInvocation fast os base) (out : State) :=
  ExpandResult a.buffers a.state.cpu out.cpu a.prk a.info a.length (fun _ => True)

theorem ProfileInvocation.sameStatus {fast os base} {a b : ProfileInvocation fast os base}
    (same : a.Public b) : a.status = b.status := by
  have pub := same.1
  simp only [ProfileInvocation.status, expandStatus, hkdfExpand, hkdfExpandScratchRequired,
    pub.length, pub.scratchCapacity, pub.outputCapacity, pub.infoCount]
  by_cases large : hkdfMaxLength < b.length
  · simp only [if_pos large, HkdfExpandResult.status]
  · by_cases small : b.buffers.scratch.bytes < 129 + b.info.bytes.size ∨
        b.buffers.output.bytes < hkdfExpandOutputRequired b.length
    · simp only [if_neg large, if_pos small, HkdfExpandResult.status]
    · simp only [if_neg large, if_neg small, HkdfExpandResult.status]

theorem ProfileInvocation.same_preflight {fast os base} {a b : ProfileInvocation fast os base}
    (same : a.Public b) :
    preflightEvents a.buffers a.state.cpu a.info a.length = preflightEvents b.buffers b.state.cpu b.info b.length :=
  ExpandFrontInvocation.preflight_public
    (a := ⟨a.state.cpu, a.buffers, a.prk, a.info, a.length, _, a.caller.front⟩)
    (b := ⟨b.state.cpu, b.buffers, b.prk, b.info, b.length, _, b.caller.front⟩) same

structure ProfileSeedTrace {fast os base} (a : ProfileInvocation fast os base) (head : State)
    (obs : List InstructionObservation) where
  checked : State
  keyed : State
  copied : Arm64.State
  keyEvents : List InstructionObservation
  keyPath : EntryKeyPath fast os (expandProfileKeyBase base)
    ⟨keyArguments base checked.cpu, checked.fpcr⟩ a.prk a.buffers.prk.bytes a.authority keyEvents keyed
  ready : PreflightResult base a.buffers a.state.cpu checked.cpu a.prk a.info a.length
  keyedResult : ExpandKeyResult base a.buffers a.state.cpu keyed.cpu a.prk a.info a.length
  copiedResult : ExpandInfoResult base a.buffers a.state.cpu copied a.prk a.info a.length
  infoSetup : runRange expand 0x7c 4 keyed.cpu = some (infoCopyArguments keyed.cpu)
  seedSetup : runRange expand 0xb8 6 copied = some (seedHeader copied)
  shape : obs = (((preflightEvents a.buffers a.state.cpu a.info a.length ++
    (rangeEvents expand 0x70 3 checked.cpu ++ keyEvents)) ++ (rangeEvents expand 0x7c 4 keyed.cpu ++
      copyPayloadEvents (routineAddress base expand + 0x8c#64) (localStack a.state.cpu)
        (a.buffers.info.base + BitVec.ofNat 64 a.info.offset) (a.buffers.scratch.base + 128#64) a.info.bytes.size)) ++
    (rangeEvents expand 0xb8 6 copied ++ rangeEvents expand 0xd0 6 (seedHeader copied)))

theorem ProfileInvocation.seed {fast os base} (a : ProfileInvocation fast os base) (success : a.status = 0) :
    ∃ head obs, a.Path a.state obs head ∧ ExpandImages fast os base head.cpu.mem ∧
      LoopInvariant base a.buffers a.state.cpu head.cpu a.prk a.info a.length 0 ∧
      Nonempty (ProfileSeedTrace a head obs) := by
  have room := expand_room_of_success success
  obtain ⟨checked, _, front, _, parameters, frontTrace⟩ := a.caller.front.preflight
  let preflight : State := ⟨checked, a.state.fpcr⟩
  have begun : a.Path a.state _ preflight := .localSteps front a.caller.loaded
  obtain ⟨keyed, _, keyRun, keyResult, keyImages, keyTrace, keyPath, keyShape⟩ :=
    a.caller.normalize_key preflight front.entry_grants (a.caller.images.localSteps front) parameters success
  have throughKey := begun.append keyRun
  obtain ⟨copied, _, infoRun, _, infoResult, infoShape, infoSetup⟩ :=
    a.caller.localMemory.copy_info room throughKey.grants keyImages.wrapper keyResult
  have throughInfo := throughKey.append (ProfileExpandPath.localSteps infoRun keyImages.wrapper)
  have infoImages := keyImages.localSteps infoRun
  obtain ⟨head, _, seedRun, _, inv, seedShape, seedSetup⟩ :=
    a.caller.localMemory.seed_loop room throughInfo.grants infoImages.wrapper infoResult
  refine ⟨⟨head, keyed.fpcr⟩, _, throughInfo.append (.localSteps seedRun infoImages.wrapper), infoImages.localSteps seedRun,
    inv, ⟨⟨preflight, keyed, copied, keyTrace, keyPath, parameters, keyResult, infoResult,
      infoSetup, seedSetup, ?_⟩⟩⟩
  rw [frontTrace, keyShape, infoShape, seedShape]

theorem ProfileSeedTrace.same_trace {fast os base} {a b : ProfileInvocation fast os base} {x y obsA obsB}
    (left : ProfileSeedTrace a x obsA) (right : ProfileSeedTrace b y obsB)
    (same : a.Public b) (success : a.status = 0) : obsA = obsB := by
  have ok := (ProfileInvocation.sameStatus same).symm.trans success
  obtain ⟨pub, stack, link⟩ := same
  have stack' : localStack a.state.cpu = localStack b.state.cpu := congrArg (· - 192#64) stack
  have atA := left.ready.destination
  have atB := right.ready.destination
  change expandStatus a.buffers a.prk a.info a.length = 0 at success
  change expandStatus b.buffers b.prk b.info b.length = 0 at ok
  rw [success] at atA
  rw [ok] at atB
  have readyAt := atA.1.trans atB.1.symm
  have readyStack := left.ready.sp.trans (stack'.trans right.ready.sp.symm)
  have keyArgs := (range_agree_on (before := []) (after := []) (by decide +kernel)
    (expand_key_arguments base left.checked.cpu atA.1) (expand_key_arguments base right.checked.cpu atB.1)
    left.ready.live right.ready.live readyAt readyStack (by simp [RegistersAgree])).1
  have keyBody := left.keyPath.same_trace right.keyPath
    ⟨readyStack, rfl, left.ready.params.prk.trans (pub.prkAddress.trans right.ready.params.prk.symm),
      congrArg (· + 96#64) readyStack, pub.prkOffset, pub.prkCount⟩
  have infoAt : left.keyed.cpu.readReg64 .x20 = right.keyed.cpu.readReg64 .x20 :=
    left.keyedResult.params.info.trans (pub.infoAddress.trans right.keyedResult.params.info.symm)
  have infoSetup := (range_agree_on (before := [.x20]) (after := []) (by decide +kernel)
    left.infoSetup right.infoSetup left.keyedResult.live right.keyedResult.live
    (left.keyedResult.pc.trans right.keyedResult.pc.symm)
    (left.keyedResult.sp.trans (stack'.trans right.keyedResult.sp.symm))
    (by intro r found; obtain rfl := List.mem_singleton.mp found; exact infoAt)).1
  have scratch : left.copied.readReg64 .x21 = right.copied.readReg64 .x21 :=
    left.copiedResult.params.scratch.trans (pub.scratchAddress.trans right.copiedResult.params.scratch.symm)
  have output : left.copied.readReg64 .x22 = right.copied.readReg64 .x22 :=
    left.copiedResult.params.output.trans (pub.outputAddress.trans right.copiedResult.params.output.symm)
  have readyPC := left.copiedResult.pc.trans right.copiedResult.pc.symm
  have readySP := left.copiedResult.sp.trans (stack'.trans right.copiedResult.sp.symm)
  have writeHeader := (range_agree_on (before := [.x21, .x22]) (after := []) (by decide +kernel)
    left.seedSetup right.seedSetup left.copiedResult.live right.copiedResult.live readyPC readySP (by
      intro r found
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl
      · exact scratch
      · exact output)).1
  have registers := (range_agree_on (before := []) (after := []) (by decide +kernel)
    (expand_seed_registers (seedHeader left.copied)) (expand_seed_registers (seedHeader right.copied))
    left.copiedResult.live right.copiedResult.live (congrArg (· + 24#64) readyPC) readySP (by simp [RegistersAgree])).1
  have begins := ProfileInvocation.same_preflight (a := a) (b := b) ⟨pub, stack, link⟩
  rw [left.shape, right.shape, begins, keyArgs, keyBody,
    infoSetup, stack', pub.infoAddress, pub.infoOffset, pub.scratchAddress, pub.infoCount, writeHeader, registers]

end Crypto.HKDFSHA256.ARM64
