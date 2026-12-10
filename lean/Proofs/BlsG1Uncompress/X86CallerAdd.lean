import Proofs.BlsG1Uncompress.X86CallerAfterCube
import Proofs.BlsG1Uncompress.X86CallerAddPreserved

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpAdd.X86_64.Standard
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def addImage (fast : Bool) : CompleteImage fast := .inr (.inl ())

def callerRhs (x : Nat) : Nat :=
  (Crypto.BlsFpMul.referenceValue (Crypto.BlsFpMul.referenceValue x x) x +
    (Crypto.BlsG1Uncompress.ARM64.imageLiteralWords .four).value) % modulus

private theorem add_target {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (res : CallerResources fast base rights s) : canonical (afterCubeTarget base .add) = true := by
  have fits : 0 < Crypto.Keccak256.byteLength Crypto.BlsFpAdd.StandardImage.x86Instructions := by decide +kernel
  have h := ((caller_code_authority res (addImage fast)).code 0 fits).1
  change canonical (afterCubeTarget base .add + 0#64) = true at h
  simpa only [BitVec.add_zero] using h

private theorem stack_field_slice {caller t : Cpu}
    (sp : t.regs.get .rsp = caller.regs.get .rsp - 264#64) (off : Nat) :
    Region.mk (t.regs.get .rsp + BitVec.ofNat 64 off) 48 =
      regionSlice (callerFrame caller) (1104 + off) 48 := by
  rw [sp, regionSlice, BitVec.ofNat_add]
  change Region.mk _ 48 = Region.mk (caller.regs.get .rsp - 1368#64 + (1104#64 + _)) 48
  congr 1
  bv_omega

private theorem caller_add_regions {base : Val} {caller s entry : Cpu}
    (sp : s.regs.get .rsp = caller.regs.get .rsp - 264#64) (e : AfterCubeEdge .add base s entry) :
    Region.mk (entry.regs.get .rdi) 48 = regionSlice (callerFrame caller) 1152 48 ∧
    Region.mk (entry.regs.get .rdx) 48 = regionSlice (callerFrame caller) 1248 48 ∧
    Region.mk (entry.regs.get .rsi) 48 = linkedLiteral false base .four ∧
    Region.mk (entry.regs.get .rsp) 8 = regionSlice (callerFrame caller) 1096 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e.left]; exact stack_field_slice sp 48
  · rw [e.addOut rfl]; exact stack_field_slice sp 144
  · rw [e.right]; rfl
  · rw [e.stack, sp, regionSlice]
    congr 1
    change caller.regs.get .rsp - 264#64 - 8#64 = caller.regs.get .rsp - 1368#64 + 1096#64
    bv_omega

private theorem caller_add_grants {fast : Bool} {base : Val} {rights : Authority} {caller s entry : Cpu}
    (res : CallerResources fast base rights caller) (sp : s.regs.get .rsp = caller.regs.get .rsp - 264#64)
    (e : AfterCubeEdge .add base s entry) :
    EntryGrants (afterCubeTarget base .add) (callerAuthority fast base caller rights) entry := by
  obtain ⟨l, o, r, k⟩ := caller_add_regions sp e
  have frame := caller_frame_valid res
  have keep (off len : Nat) (room : off + len ≤ 1368) (j : Nat) (fits : j < len) :
      let area := regionSlice (callerFrame caller) off len
      area.Contains (area.base + BitVec.ofNat 64 j) :=
    caller_region_contains_offset _ (regionSlice_valid _ _ _ frame room) j fits
  have literal (kind : Crypto.BlsG1Uncompress.ARM64.Literal) (j : Nat) (fits : j < (linkedLiteral fast base kind).bytes) :
      canonical ((linkedLiteral fast base kind).base + BitVec.ofNat 64 j) = true ∧
        (callerAuthority fast base caller rights).readable ((linkedLiteral fast base kind).base + BitVec.ofNat 64 j) :=
    caller_literal_read res kind _ (caller_region_contains_offset _ (res.image.literalValid kind) j fits)
  refine ⟨(caller_code_authority res (addImage fast)).code, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j f
    rw [show entry.regs.get .rdi = (regionSlice (callerFrame caller) 1152 48).base from congrArg Region.base l]
    exact caller_frame_slice_read res 1152 48 (by decide) _ (keep 1152 48 (by decide) j f)
  · intro j f
    rw [show entry.regs.get .rsi = (linkedLiteral fast base .four).base from congrArg Region.base r]
    exact literal .four j f
  · exact literal .addModulus
  · intro j f
    rw [show entry.regs.get .rdx = (regionSlice (callerFrame caller) 1248 48).base from congrArg Region.base o]
    exact caller_write res _ (caller_slice res 1248 48 (by decide) _ (keep 1248 48 (by decide) j f))
  · intro j f
    rw [show entry.regs.get .rdx = (regionSlice (callerFrame caller) 1248 48).base from congrArg Region.base o]
    exact caller_frame_slice_read res 1248 48 (by decide) _ (keep 1248 48 (by decide) j f)
  · intro j f
    rw [show entry.regs.get .rsp = (regionSlice (callerFrame caller) 1096 8).base from congrArg Region.base k]
    exact caller_frame_slice_read res 1096 8 (by decide) _ (keep 1096 8 (by decide) j f)

private theorem caller_add_values {fast : Bool} {base : Val} {rights : Authority} {caller s entry : Cpu} {events}
    (res : CallerResources fast base rights caller) (sp : s.regs.get .rsp = caller.regs.get .rsp - 264#64)
    (e : AfterCubeEdge .add base s entry)
    (run : LinkedReplay (completeFamily fast base) (callerAuthority fast base caller rights) caller events entry) :
    memoryWords entry (entry.regs.get .rdi) = readLimbs s.mem (s.regs.get .rsp + 48#64) ∧
    memoryWords entry (entry.regs.get .rsi) = Crypto.BlsG1Uncompress.ARM64.imageLiteralWords .four := by
  obtain ⟨l, _, r, k⟩ := caller_add_regions sp e
  have input (p : Val) : memoryWords entry p = readLimbs entry.mem p := rfl
  refine ⟨?_, ?_⟩
  · rw [input, ← show entry.regs.get .rdi = s.regs.get .rsp + 48#64 from e.left]
    apply limbs_agree
    · rw [l]; exact regionSlice_valid _ _ _ (caller_frame_valid res) (by change _ ≤ 1368; decide)
    · intro p inside
      rw [e.memory]
      have link : Region.mk (s.regs.get .rsp - 8#64) 8 = regionSlice (callerFrame caller) 1096 8 := by
        rw [← k, e.stack]
      apply write_link_frame
      · rw [link]; exact regionSlice_valid _ _ _ (caller_frame_valid res) (by change _ ≤ 1368; decide)
      · intro hit
        rw [link] at hit
        rw [l] at inside
        exact regionSlices_disjoint _ 1096 8 1152 48 (caller_frame_valid res) (by decide)
          (by change _ ≤ 1368; decide) p ⟨hit, inside⟩
  · rw [input, native_limbs, show entry.regs.get .rsi = (linkedLiteral fast base .four).base from congrArg Region.base r]
    exact caller_literal_words res run .four (by change 48 ≤ 48; decide)

private theorem caller_add_boundary {fast : Bool} {base : Val} {rights : Authority} {caller s entry : Cpu} {events}
    (res : CallerResources fast base rights caller) (sp : s.regs.get .rsp = caller.regs.get .rsp - 264#64)
    (e : AfterCubeEdge .add base s entry)
    (run : LinkedReplay (completeFamily fast base) (callerAuthority fast base caller rights) caller events entry)
    (leftBound : (memoryWords entry (entry.regs.get .rdi)).value < modulus)
    (rightBound : (memoryWords entry (entry.regs.get .rsi)).value < modulus) :
    Boundary (execute entryMoves entry) := by
  obtain ⟨_, o, _, k⟩ := caller_add_regions sp e
  obtain ⟨out, lhs, rhs, stack, mem, _, pc⟩ := prefix_effect entry e.live
  have pool : constantAddr (execute entryMoves entry) = (linkedLiteral fast base .addModulus).base := by
    unfold constantAddr
    rw [pc, e.pc, BitVec.add_assoc]
    rfl
  have outputValid : (Region.mk (entry.regs.get .rdx) 48).Valid := by
    rw [o]; exact regionSlice_valid _ _ _ (caller_frame_valid res) (by change _ ≤ 1368; decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lhs]; unfold memoryWords at *; simpa only [mem] using leftBound
  · rw [rhs]; unfold memoryWords at *; simpa only [mem] using rightBound
  · rw [pool]
    change readLimbs (execute entryMoves entry).mem (linkedLiteral fast base .addModulus).base = _
    rw [mem, native_limbs, caller_literal_words res run .addModulus (by change 48 ≤ 48; decide)]
    rfl
  · intro i
    rw [pool, out]
    apply caller_outside_delta (Region.mk (entry.regs.get .rdx) 48) outputValid
    intro hit
    rw [o] at hit
    exact caller_literal_disjoint res 1248 48 (by decide) .addModulus _ ⟨hit,
      caller_region_contains_offset _ (res.image.literalValid .addModulus) _ i.isLt⟩
  · intro i
    rw [stack, out]
    apply caller_outside_delta (Region.mk (entry.regs.get .rdx) 48) outputValid
    intro hit
    rw [o] at hit
    have valid := caller_frame_valid res
    have link : (regionSlice (callerFrame caller) 1096 8).Contains (entry.regs.get .rsp + BitVec.ofNat 64 i.val) := by
      rw [show entry.regs.get .rsp = (regionSlice (callerFrame caller) 1096 8).base from congrArg Region.base k]
      exact caller_region_contains_offset _ (regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)) _ i.isLt
    exact regionSlices_disjoint _ 1096 8 1248 48 valid (by decide) (by change _ ≤ 1368; decide) _ ⟨link, hit⟩
  · rw [stack, mem, e.stack, e.memory, Crypto.X86_64.read64_write64]
    exact caller_wrapper_target res 0x1e2 (by cases fast <;> decide +kernel)


structure CallerAddFacts (base : Val) (s out : Cpu) : Prop where
  pc : out.rip = base + 0x1e2#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 264#64
  live : out.ms = none
  checkpoint : BeforeOutput s out
  retained : (readLimbs out.mem (out.regs.get .rsp)).value = callerX s
  rhs : (readLimbs out.mem (out.regs.get .rsp + 144#64)).value = callerRhs (callerX s)

private theorem add_caller_result {fast : Bool} {base : Val} {rights : Authority} {caller start entry out : Cpu}
    (res : CallerResources fast base rights caller) (sp : start.regs.get .rsp = caller.regs.get .rsp - 264#64)
    (edge : AfterCubeEdge .add base start entry)
    (left : memoryWords entry (entry.regs.get .rdi) = readLimbs start.mem (start.regs.get .rsp + 48#64))
    (right : memoryWords entry (entry.regs.get .rsi) = Crypto.BlsG1Uncompress.ARM64.imageLiteralWords .four)
    (leftBound : (memoryWords entry (entry.regs.get .rdi)).value < modulus)
    (rightBound : (memoryWords entry (entry.regs.get .rsi)).value < modulus)
    (cube : CallerProductFacts base .cube caller start (callerX caller)
      (Crypto.BlsFpMul.referenceValue (callerX caller) (callerX caller)))
    (written : byteView out.mem = Crypto.BlsFpNeg.ARM64.writeWords
      (Crypto.BlsFpNeg.ARM64.writeWords (byteView entry.mem) (entry.regs.get .rdx)
        (Crypto.BlsFpSub.addLimbs (memoryWords entry (entry.regs.get .rdi)) (memoryWords entry (entry.regs.get .rsi))).1)
      (entry.regs.get .rdx) (Crypto.BlsFpAdd.addResidues (memoryWords entry (entry.regs.get .rdi))
        (memoryWords entry (entry.regs.get .rsi))))
    (rbp : out.regs.get .rbp = entry.regs.get .rbp)
    (r12 : out.regs.get .r12 = entry.regs.get .r12)
    (live : out.ms = none) (ret : out.rip = entry.mem.readSize .q (entry.regs.get .rsp))
    (stack : out.regs.get .rsp = entry.regs.get .rsp + 8#64) : CallerAddFacts base caller out := by
  obtain ⟨_, o, _, k⟩ := caller_add_regions sp edge
  have valid := caller_frame_valid res
  have xregion : Region.mk (start.regs.get .rsp) 48 = regionSlice (callerFrame caller) 1104 48 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using stack_field_slice sp 0
  have outputValid : (Region.mk (entry.regs.get .rdx) 48).Valid := by
    rw [o]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
  have writes (p : Val) (outside : ¬(Region.mk (entry.regs.get .rdx) 48).Contains p) :
      out.mem.read p = entry.mem.read p := by
    have delta := caller_outside_delta _ outputValid _ outside
    rw [← byteView_read, ← byteView_read, written]
    unfold Crypto.BlsFpNeg.ARM64.writeWords Arm64.Memory.read8
    rw [writeWords_outside _ _ _ 6 _ delta, writeWords_outside _ _ _ 6 _ delta]
  have kept : readLimbs out.mem (start.regs.get .rsp) = readLimbs start.mem (start.regs.get .rsp) := by
    apply limbs_agree
    · rw [xregion]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
    · intro p hx
      rw [xregion] at hx
      have outside : ¬(Region.mk (entry.regs.get .rdx) 48).Contains p := by
        rw [o]
        exact fun hp => regionSlices_disjoint _ 1104 48 1248 48 valid (by decide)
          (by change _ ≤ 1368; decide) _ ⟨hx, hp⟩
      have outsideLink : ¬(Region.mk (start.regs.get .rsp - 8#64) 8).Contains p := by
        rw [← edge.stack, k]
        exact fun hp => regionSlices_disjoint _ 1096 8 1104 48 valid (by decide)
          (by change _ ≤ 1368; decide) _ ⟨hp, hx⟩
      have linkValid : (Region.mk (start.regs.get .rsp - 8#64) 8).Valid := by
        rw [← edge.stack, k]
        exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
      calc
        out.mem.read p = entry.mem.read p := writes p outside
        _ = start.mem.read p := by
          rw [edge.memory]
          exact write_link_frame _ _ _ linkValid _ outsideLink
  have outStack : out.regs.get .rsp = start.regs.get .rsp := by rw [stack, edge.stack]; bv_omega
  refine ⟨?_, outStack.trans sp, live, ?_, ?_, ?_⟩
  · rw [ret, edge.stack, edge.memory, Crypto.X86_64.read64_write64]
    rfl
  · refine cube.checkpoint.advance (rbp.trans edge.rbp) (r12.trans edge.r12) ?_
    intro p safe
    have outside : ¬(Region.mk (entry.regs.get .rdx) 48).Contains p := by
      rw [o]
      exact fun hit => safe (caller_local_slice res 1248 48 (by decide) p hit)
    rw [writes p outside, edge.memory]
    exact caller_local_link res sp _ _ p safe
  · rw [outStack, kept, cube.retained]
  · rw [outStack, ← edge.addOut rfl, product_output _ _ _ _ written]
    have sum := Crypto.BlsFpAdd.residues_reference _ _ leftBound rightBound
    rw [sum, Crypto.BlsFpAdd.reference, Crypto.BlsFpNeg.ofLE_words, Crypto.BlsFpNeg.ofLE_words, left, right]
    change (_ + _) % modulus = _
    unfold callerRhs
    have product := cube.product
    rw [show BitVec.ofNat 64 CallerProduct.cube.out = 48#64 by rfl] at product
    exact congrArg (fun n : Nat => (n + (Crypto.BlsG1Uncompress.ARM64.imageLiteralWords .four).value) % modulus)
      product

theorem caller_rhs_paired {fast : Bool} {base : Val} {rightsA rightsB : Authority} {a b : Cpu}
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (encoded : callerEncoded a = callerEncoded b)
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64)
    (validA : Crypto.BlsFpFromBytes.inputValue (maskedCallerEncoded a) < modulus) :
    ∃ x y events,
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events x ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events y ∧
      CallerAddFacts base a x ∧ CallerAddFacts base b y ∧ events.length ≤ 40402 := by
  obtain ⟨s, t, _, sa, sb, ca, cb, cubeCount⟩ :=
    caller_cube_paired left right stackEq inputEq header encoded compressed finite validA
  obtain ⟨_, pa, pb, ea, eb, setupCount⟩ :=
    caller_after_setup .add left right sa sb ca.pc cb.pc ca.live cb.live ca.stack cb.stack stackEq (add_target left)
  obtain ⟨la, ra⟩ := caller_add_values left ca.stack ea pa
  obtain ⟨lb, rb⟩ := caller_add_values right cb.stack eb pb
  have lA : (memoryWords (AfterCubeSite.add.enter s) ((AfterCubeSite.add.enter s).regs.get .rdi)).value < modulus := by
    rw [la]
    exact ca.product ▸ Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
  have lB : (memoryWords (AfterCubeSite.add.enter t) ((AfterCubeSite.add.enter t).regs.get .rdi)).value < modulus := by
    rw [lb]
    exact cb.product ▸ Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
  have four : (Crypto.BlsG1Uncompress.ARM64.imageLiteralWords .four).value < modulus := by decide +kernel
  have rA := ra.symm ▸ four
  have rB := rb.symm ▸ four
  have sameStack : s.regs.get .rsp = t.regs.get .rsp := by rw [ca.stack, cb.stack, stackEq]
  have pu : EntryPublic (AfterCubeSite.add.enter s) (AfterCubeSite.add.enter t) := by
    constructor
    · rw [ea.pc, eb.pc]
    · rw [ea.left, eb.left, sameStack]
    · rw [ea.right, eb.right]; rfl
    · rw [ea.addOut rfl, eb.addOut rfl, sameStack]
    · rw [ea.stack, eb.stack, sameStack]
  let i := addImage fast
  obtain ⟨_, xa, yb, outcome, count⟩ := paired_add_child _ _ ea.pc eb.pc
    (caller_image_kept left pa i) (caller_image_kept right pb i) ea.live eb.live
    ⟨(caller_code_authority left i).code, (caller_code_authority left i).separate⟩
    ⟨(caller_code_authority right i).code, (caller_code_authority right i).separate⟩
    (caller_add_grants left ca.stack ea) (caller_add_grants right cb.stack eb)
    (caller_add_boundary left ca.stack ea pa lA rA) (caller_add_boundary right cb.stack eb pb lB rB) pu
  obtain ⟨wa, ua, va, spa, _⟩ := outcome (AfterCubeSite.add.enter s) (by simp)
  obtain ⟨wb, ub, vb, spb, _⟩ := outcome (AfterCubeSite.add.enter t) (by simp)
  exact ⟨_, _, _, pa.append ((xa.sumLeft _).sumRight _), pb.append ((yb.sumLeft _).sumRight _),
    add_caller_result left ca.stack ea la ra lA rA ca wa (add_preserved _ ea.live 1) (add_preserved _ ea.live 2) ua va spa,
    add_caller_result right cb.stack eb lb rb lB rB cb wb (add_preserved _ eb.live 1) (add_preserved _ eb.live 2) ub vb spb, by simp only [List.length_append]; omega⟩

end Crypto.BlsG1Uncompress.X86_64

