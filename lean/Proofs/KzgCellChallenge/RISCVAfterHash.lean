import Proofs.KzgCellChallenge.RISCVDigestEntry
import Proofs.KzgCellChallenge.RISCVHashPath
import Proofs.KzgCellChallenge.RISCVHeaderState

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.Kzg.Challenge.RISCV64 (replay_frame replay_permissions replay_readable replay_writable)
open Crypto.Kzg.Challenge.RISCV64.Digest (childScope ChildInvocation Run)
open Crypto.Poly1305.RISCV64 (Op Replay execute loaded CodeGrants)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (copy_offset_distance regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.RISCV64 (callerStack callerOutput savedRegisters)
open Crypto.Keccak256 (byteLength)

structure FullInvocation (image : Image) (base : Addr) extends Invocation image base where
  digestImage : Digest.Loaded (digestBase image base) cpu
  digestAlign : (digestBase image base).toNat % 2 = 0
  multiplyAlign : (Crypto.Kzg.FrFromDigest.RISCV64.multiplyBase (digestBase image base)).toNat % 2 = 0
  radixAlign : (Crypto.Kzg.FrFromDigest.RISCV64.radixRegion (digestBase image base)).base.toNat % 8 = 0
  constantsAlign : (Crypto.Kzg.FrFromDigest.RISCV64.constantRegion (digestBase image base)).base.toNat % 8 = 0

theorem saved_frame_outside {image : Image} {base : Addr} (c : Invocation image base)
    (p : Addr) (outside : ¬(frame c.cpu).Contains p) :
    (framed c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have valid := c.geometry.valid (frame c.cpu) (List.mem_append_right _ (by simp [exclusive]))
  have far := caller_outside_delta _ valid p outside
  change 592 ≤ (p - (frame c.cpu).base).toNat at far
  apply Crypto.HMACSHA256.RISCV64.enteredFrame_outside
  have relative : c.cpu.reg 2#5 - BitVec.ofNat 64 112 + BitVec.ofNat 64 0 =
      (frame c.cpu).base + BitVec.ofNat 64 480 := by
    change c.cpu.reg 2#5 - 112#64 + 0#64 = c.cpu.reg 2#5 - 592#64 + 480#64
    bv_omega
  change 104 ≤ (p - (c.cpu.reg 2#5 - BitVec.ofNat 64 112 + BitVec.ofNat 64 0)).toNat
  rw [relative, copy_offset_distance _ _ _ (by omega)]
  omega

theorem digest_loaded {image : Image} {base : Addr} (c : FullInvocation image base) (s : CPU)
    (same : ∀ p, c.scope.shared p → s.mem.cells p = c.cpu.mem.cells p)
    (rights : ∀ p, s.mem.perm p = c.cpu.mem.perm p) :
    Digest.Loaded (digestBase image base) s := by
  open Crypto.Kzg.FrFromDigest.RISCV64 (radixRegion constantRegion imageRegion) in
  let d := digestBase image base
  let r := radixRegion d
  let k := constantRegion d
  have rb : r ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by simp [r, d, shared, codeRegions]
  have kb : k ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by simp [k, d, shared, codeRegions]
  have read (r : Region) (member : r ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5))) (off : Nat) (fits : off + 8 ≤ r.bytes) :
      s.mem.read64 (r.base + BitVec.ofNat 64 off) = c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ ⟨_, member, caller_region_contains_offset r (c.geometry.valid _ (List.mem_append_left _ member)) _
      (by have := i.isLt; omega)⟩
  have readFour (r : Region) (member : r ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5))) (fits : 32 ≤ r.bytes) :
      readLimbs s.mem r.base = readLimbs c.cpu.mem r.base := by
    have a := read r member 0 (by omega)
    simp only [BitVec.add_zero] at a
    unfold readLimbs
    rw [a, read r member 8 (by omega), read r member 16 (by omega), read r member 24 (by omega)]
  refine ⟨?_, ?_, (congrArg _ (readFour r rb (by change _ ≤ 32; decide))).trans c.digestImage.radix,
    (readFour k kb (by change _ ≤ 40; decide)).trans c.digestImage.modulus,
    (read k kb 32 (by change _ ≤ 40; decide)).trans c.digestImage.inverse⟩
  · intro i j inside
    have member : imageRegion d i ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by
      cases i <;> simp [d, shared, codeRegions]
    have valid := c.geometry.valid _ (List.mem_append_left _ member)
    have hit := caller_region_contains_offset (imageRegion d i) valid j (by change j < byteLength i.bytes + 2; omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (same _ ⟨_, member, hit⟩))).trans (c.digestImage.code i j inside)
  · intro i
    unfold Arm64.Memory.canExec
    rw [allPerm_eq_of_perm rights (·.x) _ _]
    exact c.digestImage.executable i

theorem sha_stack {image : Image} {base : Addr} {c : Invocation image base} {entry : CPU}
    (abi : HashABI c.args c.cpu entry) :
    callerStack entry = regionSlice (frame c.cpu) 0 480 := by
  have a : entry.reg 2#5 - 480#64 = (frame c.cpu).base + BitVec.ofNat 64 0 := by
    rw [abi.stack]
    change c.cpu.reg 2#5 - 112#64 - 480#64 = c.cpu.reg 2#5 - 592#64 + 0#64
    bv_omega
  exact congrArg (fun p : Addr => (⟨p, 480⟩ : Region)) a

structure NativeDigestLinked {image : Image} {base : Addr} (c : FullInvocation image base)
    (shaOut entry mid middle out : CPU) (edge start product finish : List (List Access)) : Prop where
  edgePath : Replay image.chunks base shaOut (callArgs false ++ [callOp image false]) edge entry
  abi : Digest.ABI c.args c.cpu entry
  memory : entry.mem = shaOut.mem
  child : ∃ invoke : ChildInvocation (digestBase image base),
    invoke.cpu = Crypto.BlsFp6Mul.RISCV64.view (childScope (digestBase image base) entry) entry ∧
      Run invoke entry start product finish mid middle out
  value : encode (readLimbs out.mem (c.cpu.reg 10#5)) = referenceBytes c.args.commitments c.args.entries
  pc : out.pc = base + 546#64
  sp : out.reg 2#5 = c.cpu.reg 2#5 - 112#64

set_option maxHeartbeats 4000000 in
theorem linked_digest {image : Image} {base : Addr} (c : FullInvocation image base)
    {s shaIn shaOut : CPU} {edge sha : List (List Access)} (ready : TranscriptReady c.toInvocation s)
    (hash : NativeHashLinked c.toInvocation s shaIn shaOut edge sha)
    {ops : List Op} {events : List (List Access)}
    (prior : Replay image.chunks base c.cpu ops events s) :
    ∃ entry mid middle out edge start product finish,
      NativeDigestLinked c shaOut entry mid middle out edge start product finish := by
  let original := c.toInvocation
  have throughCall := prior.append hash.wrapper
  have saved := hash.result.saved
  have readKeep (r : Crypto.RISCV64.Reg) (x1 : r ≠ 1#5) (x10 : r ≠ 10#5) (x11 : r ≠ 11#5) :
      (called image base true (execute (callArgs true) s)).reg r = s.reg r := by
    let t := execute (callArgs true) s
    have applies : ∀ r : Crypto.RISCV64.Reg, r ≠ 10#5 → r ≠ 11#5 →
        (callArgs true).all (fun op => !(op.target == some r)) = true := by decide +kernel
    have before : t.reg r = s.reg r := execute_keeps_register _ s r (applies r x10 x11)
    have keep : (called image base true t).reg r = t.reg r := by
      simp only [called, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
      by_cases zero : r = 0#5
      · simp [zero]
      · have one : r.toNat ≠ 1 := fun h => x1 (BitVec.eq_of_toNat_eq h)
        simp [zero, Ne.symm one, Vector.getElem_set, eq_comm]
    exact keep.trans before
  have entryShape : shaIn = called image base true (execute (callArgs true) s) := by
    have exec := hash.wrapper.execution
    rw [Crypto.Poly1305.RISCV64.execute_append] at exec
    change shaIn = (callOp image true).step (execute (callArgs true) s) at exec
    have pc : (execute (callArgs true) s).pc = base + BitVec.ofNat 64 (callOffset true) := by
      rw [(call_arguments s true).1, ready.pc, BitVec.add_assoc]
      rfl
    exact exec.trans (call_effect _ _ _ _ pc)
  have result : shaOut.reg 9#5 = c.cpu.reg 10#5 := by
    have kept : shaOut.reg 9#5 = shaIn.reg 9#5 :=
      congrArg (fun v : Vector Addr 8 => v[1]) saved
    rw [kept, entryShape, readKeep _ (by decide) (by decide) (by decide), ready.result]
  have cursor : shaOut.reg 22#5 = (c.args.digest (c.cpu.reg 12#5)).base := by
    have kept : shaOut.reg 22#5 = shaIn.reg 22#5 :=
      congrArg (fun v : Vector Addr 8 => v[6]) saved
    rw [kept, entryShape, readKeep _ (by decide) (by decide) (by decide), ready.digest]
  have stack : shaOut.reg 2#5 = c.cpu.reg 2#5 - 112#64 := hash.result.stack.trans hash.abi.stack
  have held (p : Addr) (sharedByte : original.scope.shared p) : shaOut.mem.cells p = c.cpu.mem.cells p := by
    obtain ⟨r, rm, hit⟩ := sharedByte
    have w : c.args.work (c.cpu.reg 12#5) ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) :=
      by simp [exclusive]
    have f : frame c.cpu ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) :=
      by simp [exclusive]
    have absent : ¬original.scope.exclusive p := by
      rintro ⟨part, listed, there⟩
      exact c.geometry.readWrite part listed _ rm p ⟨there, hit⟩
    have noStack : ¬(callerStack shaIn).Contains p := by
      rw [sha_stack hash.abi]
      intro onStack
      have valid := c.geometry.valid _ (List.mem_append_right _ f)
      exact c.geometry.readWrite _ f _ rm p ⟨regionSlice_inside _ _ _ valid (by change _ ≤ 592; decide) _ onStack, hit⟩
    have noOut : ¬(callerOutput shaIn).Contains p := by
      have destination : callerOutput shaIn = c.args.digest (c.cpu.reg 12#5) :=
        congrArg (fun a : Addr => (⟨a,32⟩ : Region)) hash.abi.output
      rw [destination]
      intro here
      exact c.geometry.readWrite _ w _ rm p
        ⟨digest_inside (c.geometry.valid _ (List.mem_append_right _ w)) _ here, hit⟩
    exact (hash.result.frame p noStack noOut).trans (replay_frame throughCall c.permissions p absent)
  have perms (p : Addr) : shaOut.mem.perm p = c.cpu.mem.perm p :=
    (hash.path.perm p).trans (replay_permissions throughCall p)
  have code : loaded image.chunks base shaOut := by
    intro j inside
    have listed : codeRegion image base ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by simp [shared, codeRegions]
    have valid := c.geometry.valid _ (List.mem_append_left _ listed)
    have point := caller_region_contains_offset _ valid j (by change j < byteLength image.chunks + 2; omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (held _ ⟨_, listed, point⟩))).trans (c.wrapper j inside)
  have exec : CodeGrants image.chunks base shaOut := by
    refine ⟨original.wrapper_grants.align, ?_⟩
    unfold Arm64.Memory.canExec
    rw [allPerm_eq_of_perm perms (·.x) _ _]
    exact original.wrapper_grants.executable
  let entry := called image base false (execute (callArgs false) shaOut)
  obtain ⟨jumpEvents, jump⟩ := prepared_edge false hash.returned code exec
  have spec := call_entry (image := image) (base := base) false shaOut
  have abi : Digest.ABI c.args c.cpu entry := ⟨spec.2.2.1.trans result,
    spec.2.2.2.1.trans cursor, spec.2.2.2.2.1.trans stack⟩
  have link : entry.reg 1#5 = base + 546#64 := spec.2.1
  have linkAlign : (entry.reg 1#5).toNat % 2 = 0 := by
    rw [link, BitVec.toNat_add]
    change ((base.toNat + 546) % 2 ^ 64) % 2 = 0
    have := c.baseAligned
    omega
  have memory : entry.mem = shaOut.mem := spec.2.2.2.2.2
  let child := Digest.invocation original entry abi spec.1
    (digest_loaded c entry (fun p h => memory ▸ held p h) (fun p => memory ▸ perms p))
    (fun p h => memory ▸ (hash.path.permissions p 1).2 (replay_readable throughCall p 1 (c.readable p h)))
    (fun p h => memory ▸ (hash.path.permissions p 1).1.trans ((replay_writable throughCall p 1).trans (c.writable p h)))
    c.digestAlign c.multiplyAlign linkAlign c.radixAlign c.constantsAlign
  have projected : child.cpu = Crypto.BlsFp6Mul.RISCV64.view (childScope (digestBase image base) entry) entry := rfl
  obtain ⟨start, body, finish, mid, middle, out, ran⟩ := Crypto.Kzg.Challenge.RISCV64.Digest.execute child projected
  have value := Crypto.Kzg.Challenge.RISCV64.Digest.real_bytes ran projected
  change encode (readLimbs out.mem (entry.reg 11#5)) =
    Crypto.Kzg.FrFromDigest.referenceBytes (digestAt entry.mem (entry.reg 10#5)) at value
  rw [abi.output, abi.input, memory, ← hash.abi.output, hash.result.result] at value
  change _ = Crypto.Kzg.FrFromDigest.referenceBytes (Crypto.Reference.sha256 (message c.args.commitments c.args.entries)).2 at value
  rw [digest_call_result _ _ c.geometry.shaLength] at value
  have ret := Crypto.Kzg.Challenge.RISCV64.Digest.real_control ran projected
  exact ⟨entry, mid, middle, out, jumpEvents, start, body, finish,
    jump, abi, memory, ⟨child, projected, ran⟩, value, ret.1.trans link, ret.2.1.trans abi.stack⟩

end Crypto.Kzg.CellChallenge.RISCV64
