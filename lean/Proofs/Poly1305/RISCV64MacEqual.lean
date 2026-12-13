import Proofs.Poly1305.BlocksPermissionView
import Proofs.RISCV64.Generated.SailPoly1305InitDecode
import Proofs.RISCV64.Generated.SailPoly1305BlocksDecode
import Proofs.RISCV64.Generated.SailPoly1305EmitDecode
import Proofs.RISCV64.Generated.SailPoly1305MacDecode
import Proofs.Poly1305.RISCV64SailLinkedSchedule
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.Poly1305.RISCV64MacTrace

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (SailTransfer)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_reconstruct read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot within_scope)
open Crypto.Keccak256 (instructionAt)
open Crypto.ChaCha20 (readBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (poly1305)

private def keepsRuntime (op : Op) : Bool := op.target != some 3#5 && op.target != some 4#5

private theorem decoded_mac_keeps (r : CallRoutine) (member : r ∈ macRoutines) (off : Nat) (op : Op)
    (got : decodeAt (routineInstructions r) off = some op) : keepsRuntime op = true := by
  have all : macRoutines.all (fun routine => ((decoded (routineInstructions routine)).getD []).all
      (fun member => keepsRuntime member.2)) = true := by decide +kernel
  have table := List.all_eq_true.mp all r member
  unfold decodeAt instructionAt at got
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨row, taken, decoded⟩ := Option.bind_eq_some_iff.mp found
  have value : row.2 = op := Option.some.inj decoded
  rw [scanned, Option.getD_some] at table
  exact value ▸ List.all_eq_true.mp table row (List.mem_of_find?_eq_some taken)

private theorem fetched_mac_keeps {base : Word} {r : CallRoutine} {s : CPU} {op : Op}
    (member : r ∈ macRoutines)
    (loadedHere : loaded (routineInstructions r) (routineAddress base r) s)
    (fetches : fetch (routineInstructions r) (routineAddress base r) s = some op) : keepsRuntime op = true := by
  let address := routineAddress base r
  let offset := (s.pc - address).toNat
  cases known : decodeAt (routineInstructions r) offset with
  | none =>
    change ((decodeAt _ offset).bind fun expected =>
      decodeChunk (Crypto.Keccak256.fetchBytes (fun p => UInt8.ofBitVec (s.mem.read8 p)) s.pc expected.width)) = some op at fetches
    rw [known] at fetches
    contradiction
  | some actual =>
    have reconstruction : s.pc = address + BitVec.ofNat 64 offset := (address_reconstruct _ _).symm
    have reads := fetch_loaded loadedHere reconstruction (s.pc - address).isLt known
    have same := Option.some.inj (reads.symm.trans fetches)
    exact same ▸ decoded_mac_keeps r member offset actual known

private theorem mac_replay_keeps {base : Word} {s t : CPU} {trace : List (List Access)}
    (run : LinkedReplay macRoutines base s trace t)
    (source : ∀ r ∈ macRoutines, loaded (routineInstructions r) (routineAddress base r) s)
    (grants : ∀ r ∈ macRoutines, CodeGrants (routineInstructions r) (routineAddress base r) s) :
    t.reg 3#5 = s.reg 3#5 ∧ t.reg 4#5 = s.reg 4#5 := by
  induction run with
  | nil => exact ⟨rfl, rfl⟩
  | @step s t r op events member fetches allowed rest ih =>
    have safe := fetched_mac_keeps member (source r member) fetches
    simp only [keepsRuntime, Bool.and_eq_true] at safe
    obtain ⟨gp, tp⟩ := safe
    have frozen (r : CallRoutine) (hr : r ∈ macRoutines) := loaded_after_instruction (source r hr) (grants r hr) allowed
    obtain ⟨first, second⟩ := ih frozen (fun r hr => (grants r hr).keep op)
    exact ⟨first.trans (op.keeps_register _ _ (bne_iff_ne.mp gp)), second.trans (op.keeps_register _ _ (bne_iff_ne.mp tp))⟩


private noncomputable def MacInvocation.proofView {base : Word} (call : MacInvocation base) :
    MacInvocation base where
  cpu := {call.cpu with mem := blocksPermissionView (macScope base call.cpu call.message) call.cpu.mem}
  pc := call.pc
  code r member i hi := by
    change UInt8.ofBitVec ((blocksPermissionView _ _).read8 _) = _
    rw [blocksView_read8]
    exact call.code r member i hi
  codeGrants r member :=
    ⟨(call.codeGrants r member).align, blocksView_exec _ _ _ _ (fun i hi =>
      .inl (.inr (.inr (.inr ⟨r, member,
        caller_region_contains_offset _ (call.codeExtent r member) i (by
          change i < Crypto.Keccak256.byteLength (routineInstructions r) + 2
          omega)⟩)))) (call.codeGrants r member).executable⟩
  codeExtent := call.codeExtent
  stackAlign := call.stackAlign
  returnAlign := call.returnAlign
  messageAlign := call.messageAlign
  tagAlign := call.tagAlign
  key := call.key
  message := call.message
  keyEncoding := by
    rw [← call.keyEncoding]
    apply Vector.ext
    intro i hi
    simp only [readBytes, Vector.getElem_ofFn, blocksView_read8]
    rfl
  layout := call.layout
  encoded :=
    ⟨(blocksView_read64 _ _ _).trans call.encoded.size,
      (blocksView_read64 _ _ _).trans call.encoded.offset,
      (blocksView_read64 _ _ _).trans call.encoded.count,
      fun i => (blocksView_read8 _ _ _).trans (call.encoded.bytes i)⟩
  keyExtent := call.keyExtent
  tagExtent := call.tagExtent
  stackExtent := call.stackExtent
  messageCapacity := call.messageCapacity
  messageCapacityValid := call.messageCapacityValid
  messageFits := call.messageFits
  stackKey := call.stackKey
  stackTag := call.stackTag
  stackCapacity := call.stackCapacity
  tagCapacity := call.tagCapacity
  tagKey := call.tagKey
  stackCode := call.stackCode
  tagCode := call.tagCode
  keyRead p h := blocksView_read _ _ p (.inl (.inl h)) (call.keyRead p h)
  headerRead p h := blocksView_read _ _ p (.inl (.inr (.inl h))) (call.headerRead p h)
  payloadRead p h := blocksView_read _ _ p (.inl (.inr (.inr (.inl h)))) (call.payloadRead p h)
  stackRead p h := blocksView_read _ _ p (.inr (.inl h)) (call.stackRead p h)
  stackWrite p h := blocksView_write _ _ p (.inl h) (call.stackWrite p h)
  tagWrite p h := blocksView_write _ _ p (.inr h) (call.tagWrite p h)

private theorem mac_owned {base : Word} (call : MacInvocation base) {events}
    (model : MacTrace call events) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess (macScope base call.cpu call.message) (memoryEvent a) := by
  obtain ⟨_, other, run, _, _, trace⟩ := mac_serial call.proofView
  have same : SameMacPublic call call.proofView := rfl
  rw [model.public same trace]
  exact run.borrowed_accesses blocksView_rv

structure MacInvocation.Environment {base : Word} (call : MacInvocation base) where
  schedule : MemorySchedule (macScope base call.cpu call.message).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (macScope base call.cpu call.message) (event tick s)

structure MacResult {base : Word} (call : MacInvocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = 0#64
  returns : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  gp : out.reg 3#5 = call.cpu.reg 3#5
  tp : out.reg 4#5 = call.cpu.reg 4#5
  tag : readBytes out.mem (macTagRegion call.cpu).base 16 = poly1305 call.key call.message.bytes
  frame : ∀ p, (macScope base call.cpu call.message).protected p → ¬(macStackRegion call.cpu).Contains p →
    ¬(macTagRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem mac_scheduled {base : Word} (call : MacInvocation base) (env : call.Environment) :
    ∃ out events, LinkedSchedule macRoutines base env.schedule 0 call.cpu events out ∧
      events.length ≤ 2877 + 160 * macFullLength call.message.bytes.size ∧ MacResult call out ∧
      MacTrace call events ∧ ∀ e ∈ events, ∀ a ∈ e, CallAccess (macScope base call.cpu call.message) (memoryEvent a) := by
  obtain ⟨serial, events, run, bound, result, observed⟩ := mac_serial call
  have access := mac_owned call observed
  have code (r : CallRoutine) (inImage : r ∈ macRoutines) (i : Nat)
      (inside : i < Crypto.Keccak256.byteLength (routineInstructions r)) :
      (macScope base call.cpu call.message).protected (routineAddress base r + BitVec.ofNat 64 i) :=
    .inl (.inr (.inr (.inr ⟨r, inImage, caller_region_contains_offset _ (call.codeExtent r inImage) i (by change i < Crypto.Keccak256.byteLength (routineInstructions r) + 2; omega)⟩)))
  obtain ⟨out, actual, preserved⟩ := run.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (access e he a ha)) code
  have reg (r : Reg) : out.reg r = serial.reg r := by
    simp only [Crypto.RISCV64.CPU.reg, preserved.registers]
  have ⟨gp, tp⟩ := mac_replay_keeps run call.code call.codeGrants
  refine ⟨out, events, actual, bound, ⟨(reg _).trans result.status, preserved.pc.symm.trans result.returns,
    (reg _).trans result.stack, fun i => (reg _).trans (result.saved i), (reg _).trans gp, (reg _).trans tp, ?_, ?_⟩,
    observed, access⟩
  · rw [← result.tag]
    apply Vector.ext
    intro i hi
    have owned : (macScope base call.cpu call.message).protected ((macTagRegion call.cpu).base + BitVec.ofNat 64 i) :=
      .inr (.inr (caller_region_contains_offset _ call.tagExtent i hi))
    simp only [readBytes, Vector.getElem_ofFn]
    rw [read8_of_cell _ (preserved.memory _ owned).symm]
  · intro p owned stack tag
    refine (preserved.memory p owned).symm.trans ?_
    exact result.frame p (caller_outside_delta _ call.stackExtent p stack) (caller_outside_delta _ call.tagExtent p tag)

private def MacScopeTrace {base : Word} (call : MacInvocation base)
    (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e, CallAccess (macScope base call.cpu call.message) (memoryEvent a)

def macSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := MacInvocation
  Environment := MacInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => macScope base call.cpu call.message
  accesses := List.map memoryEvent
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := MacResult
  stepBound := fun call => 2877 + 160 * macFullLength call.message.bytes.size
  scheduled := fun {base} call env events out =>
    LinkedSchedule macRoutines base env.schedule 0 call.cpu events out ∧ MacScopeTrace call events
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule macRoutines base env.schedule 0 call.cpu events out ∧ MacScopeTrace call events ∧ cost = events.length
  samePublic := SameMacPublic

namespace poly1305_mac

def symbolicRequirements : Stateless.Requirements := macSpecification.requirements

theorem symbolicEqual : Stateless.Equal symbolicRequirements := by
  refine macSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, actual, bound, result, _, allowed⟩ := mac_scheduled call env
    refine ⟨out, events, ⟨actual, allowed⟩, bound, result, ?_⟩
    intro e he access ha
    obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
    exact allowed e he a member
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, actualA, _, _, traceA, allowedA⟩ := mac_scheduled a envA
    obtain ⟨outB, obsB, actualB, _, _, traceB, allowedB⟩ := mac_scheduled b envB
    rw [← traceA.public same traceB] at actualB allowedB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, allowedA, rfl⟩, ⟨actualB, allowedB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact ⟨h.1, h.2.1⟩

/-- Live Sail machine and board constraints for each scheduled memory snapshot. -/
structure SailEnvironment {base : Word} (call : MacInvocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ∀ r ∈ macRoutines, ChunkCodePlacement (routineInstructions r) (routineAddress base r) call.cpu.mem
  suffix : ∀ r ∈ macRoutines,
    let stop := routineAddress base r + BitVec.ofNat 64 (Crypto.Keccak256.byteLength (routineInstructions r))
    call.cpu.mem.read8 stop = 0x13#8 ∧ call.cpu.mem.read8 (stop + 1#64) = 0x00#8
  ram : ∀ p, (macScope base call.cpu call.message).protected p → RAMWindow p 1


def sailTransfer : SailTransfer macSpecification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path
    have certify (m : Machine) (r : CallRoutine) (member : r ∈ macRoutines)
        (idx : Nat) (profile : DecodeProfile m) (hi : idx < (routineInstructions r).length) :
        ChunkImageDecodeAt polyInstruction decodeChunk (routineInstructions r) m idx := by
      cases r <;> simp [macRoutines] at member
      · apply poly1305initDecodeAtStarts m profile idx
        rw [← Option.some.inj poly1305initDecodeStartsComplete]
        exact List.mem_range.mpr hi
      · apply poly1305blocksDecodeAtStarts m profile idx
        rw [← Option.some.inj poly1305blocksDecodeStartsComplete]
        exact List.mem_range.mpr hi
      · apply poly1305emitDecodeAtStarts m profile idx
        rw [← Option.some.inj poly1305emitDecodeStartsComplete]
        exact List.mem_range.mpr hi
      · apply poly1305macDecodeAtStarts m profile idx
        rw [← Option.some.inj poly1305macDecodeStartsComplete]
        exact List.mem_range.mpr hi
    have valid : ∀ r ∈ macRoutines, ((routineInstructions r).all
        fun bytes => (decodeChunk bytes).any validPoly) = true := by
      intro r member
      cases r <;> simp [macRoutines] at member <;> decide +kernel
    have facts := LinkedSchedule.placement path.1 call.code env.placement (by
      intro r member j hj
      exact .inl (.inr (.inr (.inr ⟨r, member, caller_region_contains_offset _ (call.codeExtent r member) j (by change j < Crypto.Keccak256.byteLength (routineInstructions r) + 2; omega)⟩))))
      (by
        intro tick cpu r member grant
        simp only [Arm64.Memory.canExec, Crypto.ARM64.Imported.allPerm_true_iff] at grant ⊢
        intro i hi
        have held := caller_region_contains_offset _ (call.codeExtent r member) i hi
        have cells := env.legacy.schedule.preserves tick cpu _ (.inl (.inr (.inr (.inr ⟨r, member, held⟩))))
        change ((env.legacy.schedule.advance tick cpu).perm _).x = true
        rw [show (env.legacy.schedule.advance tick cpu).perm _ = cpu.mem.perm _ from ?_]
        · exact grant i hi
        · unfold Arm64.Memory.perm
          change cpu.mem.cells (routineAddress base r + BitVec.ofNat 64 i) =
            (env.legacy.schedule.advance tick cpu).cells (routineAddress base r + BitVec.ofNat 64 i) at cells
          rw [cells]) (by
        intro e he a ha kind
        exact data_window_of_scope (path.2 e he a ha) env.ram kind)
    obtain ⟨actual, run, final, system⟩ :=
      LinkedSchedule.to_sail path.1 facts valid certify env.board env.initial
    exact ⟨actual, run, final, system⟩

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ => ()) (fun timed => ⟨timed.1, timed.2.1⟩)

#print axioms equal

end poly1305_mac
end Crypto.Poly1305.RISCV64
