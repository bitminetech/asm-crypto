import Proofs.KzgChallenge.RISCVDigestEntry

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (Op Replay execute loaded CodeGrants)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (copy_offset_distance regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Keccak256 (byteLength)

structure FullInvocation (image : Image) (base : Addr) extends Invocation image base where
  digestImage : Digest.Loaded (digestBase image base) cpu
  digestAlign : (digestBase image base).toNat % 2 = 0
  multiplyAlign : (Crypto.Kzg.FrFromDigest.RISCV64.multiplyBase (digestBase image base)).toNat % 2 = 0
  radixAlign : (Crypto.Kzg.FrFromDigest.RISCV64.radixRegion (digestBase image base)).base.toNat % 8 = 0
  constantsAlign : (Crypto.Kzg.FrFromDigest.RISCV64.constantRegion (digestBase image base)).base.toNat % 8 = 0

theorem saved_frame_outside {image : Image} {base : Addr} (c : Invocation image base)
    (p : Addr) (outside : ¬(ownedStack c.cpu).Contains p) :
    (framed c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have valid := c.valid (ownedStack c.cpu) (List.mem_append_right _ (by simp [exclusiveRegions]))
  have far := caller_outside_delta _ valid p outside
  change 592 ≤ (p - (ownedStack c.cpu).base).toNat at far
  apply Crypto.HMACSHA256.RISCV64.enteredFrame_outside
  have relative : c.cpu.reg 2#5 - BitVec.ofNat 64 112 + BitVec.ofNat 64 0 =
      (ownedStack c.cpu).base + BitVec.ofNat 64 480 := by
    change c.cpu.reg 2#5 - 112#64 + 0#64 = c.cpu.reg 2#5 - 592#64 + 480#64
    bv_omega
  change 104 ≤ (p - (c.cpu.reg 2#5 - BitVec.ofNat 64 112 + BitVec.ofNat 64 0)).toNat
  rw [relative, copy_offset_distance _ _ _ (by omega)]
  omega

theorem hash_shared {image : Image} {base : Addr} {c : Invocation image base}
    {work entry out : CPU} {ops : List Op} {events sha : List (List Access)}
    (h : HashPath c work ops events sha entry out) (p : Addr) (held : (scope image base c.cpu).shared p) :
    out.mem.cells p = c.cpu.mem.cells p := by
  obtain ⟨r, member, hit⟩ := held
  have w : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have s : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have sv := c.valid _ (List.mem_append_right _ s)
  have noWork : ¬(workRegion c.cpu).Contains p := fun here => c.borrow _ w _ member p ⟨here, hit⟩
  have noStack : ¬(ownedStack c.cpu).Contains p := fun here => c.borrow _ s _ member p ⟨here, hit⟩
  exact (h.frame p noWork (fun hit => noStack (regionSlice_inside _ _ _ sv (by change _ ≤ 592; decide) p hit))).trans
    (saved_frame_outside c p noStack)

private theorem digest_loaded {image : Image} {base : Addr} (c : FullInvocation image base) (s : CPU)
    (same : ∀ p, (scope image base c.cpu).shared p → s.mem.cells p = c.cpu.mem.cells p)
    (rights : ∀ p, s.mem.perm p = c.cpu.mem.perm p) :
    Digest.Loaded (digestBase image base) s := by
  open Crypto.Kzg.FrFromDigest.RISCV64 (radixRegion constantRegion imageRegion) in
  let d := digestBase image base
  let r := radixRegion d
  let k := constantRegion d
  have rb : r ∈ sharedRegions image base c.cpu := by simp [r, d, sharedRegions]
  have kb : k ∈ sharedRegions image base c.cpu := by simp [k, d, sharedRegions]
  have read (r : Region) (member : r ∈ sharedRegions image base c.cpu) (off : Nat) (fits : off + 8 ≤ r.bytes) :
      s.mem.read64 (r.base + BitVec.ofNat 64 off) = c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ ⟨_, member, caller_region_contains_offset r (c.valid _ (List.mem_append_left _ member)) _
      (by have := i.isLt; omega)⟩
  have readFour (r : Region) (member : r ∈ sharedRegions image base c.cpu) (fits : 32 ≤ r.bytes) :
      readLimbs s.mem r.base = readLimbs c.cpu.mem r.base := by
    have a := read r member 0 (by omega)
    simp only [BitVec.add_zero] at a
    unfold readLimbs
    rw [a, read r member 8 (by omega), read r member 16 (by omega), read r member 24 (by omega)]
  refine ⟨?_, ?_, (congrArg _ (readFour r rb (by change _ ≤ 32; decide))).trans c.digestImage.radix,
    (readFour k kb (by change _ ≤ 40; decide)).trans c.digestImage.modulus,
    (read k kb 32 (by change _ ≤ 40; decide)).trans c.digestImage.inverse⟩
  · intro i j inside
    have member : imageRegion d i ∈ sharedRegions image base c.cpu := by
      cases i <;> simp [d, sharedRegions]
    have valid := c.valid _ (List.mem_append_left _ member)
    have hit := caller_region_contains_offset (imageRegion d i) valid j (by change j < byteLength i.bytes + 2; omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (same _ ⟨_, member, hit⟩))).trans (c.digestImage.code i j inside)
  · intro i
    unfold Arm64.Memory.canExec
    rw [allPerm_eq_of_perm rights (·.x) _ _]
    exact c.digestImage.executable i

structure DigestPath {image : Image} {base : Addr} (c : FullInvocation image base)
    {work shaEntry hashed : CPU} {ops : List Op} {head sha : List (List Access)}
    (h : HashPath c.toInvocation work ops head sha shaEntry hashed)
    (child : Digest.ChildInvocation (digestBase image base))
    (edgeOps : List Op) (edge early multiply tail : List (List Access)) (before middle final out : CPU) : Prop where
  edgePath : Replay image.chunks base hashed edgeOps edge before
  shape : edge = Crypto.Poly1305.RISCV64.observations (fragmentOps image .digestArgs) hashed ++
    [[.fetch (base + BitVec.ofNat 64 (callOffset false)) 4]]
  abi : Digest.ABI c.cpu before
  link : before.reg 1#5 = base + 186#64
  projected : child.cpu = Crypto.BlsFp6Mul.RISCV64.view (Digest.childScope (digestBase image base) before) before
  digest : Digest.Run child before early multiply tail middle final out
  value : encode (readLimbs out.mem (resultRegion c.cpu).base) = referenceBytes c.blob c.commitment
  returned : out.pc = base + 186#64
  stack : out.reg 2#5 = c.cpu.reg 2#5 - 112#64
  frame : ∀ p, ¬(workRegion c.cpu).Contains p →
    ¬(regionSlice (ownedStack c.cpu) 0 480).Contains p → ¬(resultRegion c.cpu).Contains p →
      out.mem.cells p = (framed c.cpu).mem.cells p

set_option maxHeartbeats 5500000 in
theorem runs_digest {image : Image} {base : Addr} (c : FullInvocation image base)
    {work shaEntry hashed : CPU} {ops : List Op} {head sha : List (List Access)}
    (h : HashPath c.toInvocation work ops head sha shaEntry hashed) :
    ∃ child edgeOps edge early multiply tail before middle final out,
      DigestPath c h child edgeOps edge early multiply tail before middle final out := by
  let original := c.toInvocation
  have code : loaded image.chunks base hashed := by
    intro i inside
    let region := codeRegion image base
    have member : region ∈ sharedRegions image base c.cpu := by simp [region, sharedRegions]
    have valid := c.valid _ (List.mem_append_left _ member)
    have hit := caller_region_contains_offset region valid i (by change i < byteLength image.chunks + 2; omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (hash_shared h _ ⟨_, member, hit⟩))).trans (c.wrapper i inside)
  have permissions : ∀ p, hashed.mem.perm p = c.cpu.mem.perm p := fun p =>
    (h.serial.perm p).trans (replay_permissions h.wrapper p)
  have text : CodeGrants image.chunks base hashed := by
    refine ⟨original.wrapper_grants.align, ?_⟩
    unfold Arm64.Memory.canExec
    rw [allPerm_eq_of_perm permissions (·.x) _ _]
    exact original.wrapper_grants.executable
  have data : Crypto.Poly1305.RISCV64.DataGrants (fragmentOps image .digestArgs) hashed := by
    rw [(exact_callee_args image).2]
    exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  obtain ⟨setup, moved⟩ := fetched_fragment image base .digestArgs hashed h.returned code text data
  have effect : execute (fragmentOps image .digestArgs) hashed = readyCallee hashed false := by
    rw [(exact_callee_args image).2, callee_argument_effect]
  rw [effect] at moved
  let args := readyCallee hashed false
  have pc : args.pc = base + BitVec.ofNat 64 (callOffset false) := by
    change hashed.pc + 14#64 = _
    rw [h.returned, BitVec.add_assoc]
    rfl
  obtain ⟨next, nextText⟩ := moved.keeps_code code text
  have edge := edge_path image base false args pc next nextText
  have linked := moved.append edge
  let entry := called image base false args
  have abi : Digest.ABI c.cpu entry := by
    have registers (r : Crypto.RISCV64.Reg) :
        entry.reg r = (args.put 1#5 (base + BitVec.ofNat 64 (callOffset false + 4))).reg r := rfl
    constructor <;> rw [registers]
    all_goals simp (config := {decide := true}) [args, readyCallee, h.scratch, h.destination, h.stack]
  have imagePC : entry.pc = digestBase image base := rfl
  have link : entry.reg 1#5 = base + 186#64 := by
    simp (config := {decide := true}) [entry, called, callOffset, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  have align : (entry.reg 1#5).toNat % 2 = 0 := by
    rw [link, BitVec.toNat_add]
    change ((base.toNat + 186) % 2 ^ 64) % 2 = 0
    have := c.baseAligned
    omega
  have memory : entry.mem = hashed.mem := rfl
  let child := Digest.invocation original entry abi imagePC
    (digest_loaded c entry (fun p held => memory ▸ hash_shared h p held) (fun p => memory ▸ permissions p))
    (fun p held => (memory ▸ (h.serial.permissions p 1).2 (replay_readable h.wrapper p 1 (c.readable p held))))
    (fun p held => (memory ▸ (h.serial.permissions p 1).1.trans ((replay_writable h.wrapper p 1).trans (c.writable p held))))
    c.digestAlign c.multiplyAlign align c.radixAlign c.constantsAlign
  have projection : child.cpu = Crypto.BlsFp6Mul.RISCV64.view (Digest.childScope (digestBase image base) entry) entry := rfl
  obtain ⟨a, b, d, mid, final, out, ran⟩ := Digest.execute child projection
  have value := Digest.real_bytes ran projection
  change encode (readLimbs out.mem (entry.reg 10#5)) =
    Crypto.Kzg.FrFromDigest.referenceBytes (digestAt entry.mem (entry.reg 11#5)) at value
  rw [abi.output, abi.input, memory, h.digest, digest_call_result] at value
  have control := Digest.real_control ran projection
  refine ⟨child, _, _, a, b, d, entry, mid, final, out, linked, by rw [moved.observations_eq, ← pc], abi, link, projection, ran, value,
    control.1.trans link, control.2.1.trans abi.stack, ?_⟩
  intro p noWork noStack noOutput
  have contain (hit : (Crypto.Kzg.FrFromDigest.RISCV64.stackRegion entry).Contains p) :
      (regionSlice (ownedStack c.cpu) 0 480).Contains p := by
    have addr : entry.reg 2#5 - 224#64 = (ownedStack c.cpu).base + BitVec.ofNat 64 256 := by
      change entry.reg 2#5 - 224#64 = c.cpu.reg 2#5 - 592#64 + BitVec.ofNat 64 256
      rw [abi.stack]
      bv_omega
    have eq : Crypto.Kzg.FrFromDigest.RISCV64.stackRegion entry =
        regionSlice (ownedStack c.cpu) 256 224 := congrArg (fun a => (⟨a,224⟩ : Region)) addr
    rw [eq] at hit
    have valid := c.valid (ownedStack c.cpu) (List.mem_append_right _ (by simp [exclusiveRegions]))
    exact Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ valid (by decide) (by decide)
      (by change _ ≤ 592; decide) p hit
  have noCallee : ¬(Digest.childScope (digestBase image base) entry).exclusive p := by
    rintro (dest | stack)
    · have a : Crypto.Kzg.FrFromDigest.RISCV64.outputRegion entry = resultRegion c.cpu :=
        congrArg (fun x => (⟨x,32⟩ : Region)) abi.output
      exact noOutput (a ▸ dest)
    · exact noStack (contain stack)
  exact (ran.frame p noCallee).trans (h.frame p noWork noStack)

end Crypto.Kzg.Challenge.RISCV64
