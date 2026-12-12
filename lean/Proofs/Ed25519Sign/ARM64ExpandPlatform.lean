import Proofs.Ed25519Sign.ARM64ExpandPlatformImage

namespace Crypto.Ed25519.Sign.ARM64.Expander

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.Expand.ARM64 (Invocation shaBase expandProgram)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linked_keeps_permissions)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.SHA512OneShot (memoryView)

structure PlatformImage (profile : Crypto.Ed25519.Expand.ARM64.LinkProfile)
    (base : Word) (m : Arm64.Memory) : Prop where
  expand : (expandProgram profile base).CodeLoaded m
  pieces : ∀ p : SHAPiece, (p.program (shaBase profile base + BitVec.ofNat 64 p.start)).CodeLoaded m
  shaValid : (⟨shaBase profile base, 2352⟩ : Region).Valid
  executable : ∀ p, (m.perm p).x = true →
    (⟨base, 156⟩ : Region).Contains p ∨ (⟨shaBase profile base, 1640⟩ : Region).Contains p

private theorem pcAligned {image : Program} {s : State} {op : Instr}
    (fetched : image.fetchMem s.mem s.pc = some op) : s.pc.toNat % 4 = 0 := by
  unfold Program.fetchMem at fetched
  split at fetched
  · contradiction
  split at fetched
  · contradiction
  · exact of_not_not ‹¬s.pc.toNat % 4 ≠ 0›

private theorem pos {pc base : Word} (within : base.toNat ≤ pc.toNat) :
    (pc - base).toNat = pc.toNat - base.toNat :=
  BitVec.toNat_sub_of_le (show base ≤ pc from within)

private theorem expandBase (profile : Crypto.Ed25519.Expand.ARM64.LinkProfile) (base : Word) :
    (expandProgram profile base).base = base := rfl

private theorem expandSize (profile : Crypto.Ed25519.Expand.ARM64.LinkProfile) (base : Word) :
    (expandProgram profile base).code.length = 156 := by
  change (expandProgram profile 0#64).code.length = 156
  cases profile <;> decide +kernel

private theorem expandNoExtern (profile : Crypto.Ed25519.Expand.ARM64.LinkProfile) (base pc : Word) :
    ((expandProgram profile base).externAt? pc).isSome = false := by cases profile <;> rfl

private theorem shaNoExtern (p : SHAPiece) (base pc : Word) :
    ((p.program base).externAt? pc).isSome = false := by cases p <;> rfl

set_option maxHeartbeats 1400000 in
private theorem staticInstruction {profile base} {s : State} {image : Program} {op : Instr} (q : PlatformImage profile base s.mem)
    (fetched : image.fetchMem s.mem s.pc = some op) : platformInstruction op = true := by
  have aligned := pcAligned fetched
  have exec := fetchMem_some_canExec _ _ _ _ fetched
  unfold Arm64.Memory.canExec at exec
  have first := (allPerm_true_iff _ _ _ _).mp exec 0 (by decide)
  have executable : (s.mem.perm s.pc).x = true := by simpa using first
  have inside := q.executable s.pc executable
  rcases inside with root | sha
  · have bound : base.toNat ≤ s.pc.toNat ∧ s.pc.toNat < base.toNat + 156 := root
    have baseAligned := (codeLoaded_iff.mp q.expand).1
    rw [expandBase] at baseAligned
    apply fetchedPlatform q.expand (expandImagePlatform profile base) (expandNoExtern profile base s.pc) _ _ fetched
    · rw [expandBase, pos bound.1]
      omega
    · rw [expandBase, expandSize, pos bound.1]
      omega
  · let shaPtr := shaBase profile base
    have bounds : shaPtr.toNat ≤ s.pc.toNat ∧ s.pc.toNat < shaPtr.toNat + 1640 := sha
    have shaAligned := (codeLoaded_iff.mp (q.pieces .oneShot)).1
    rw [SHAPiece.staticBase] at shaAligned
    have shaAligned' : shaPtr.toNat % 4 = 0 := by simpa [SHAPiece.start, shaPtr] using shaAligned
    let off := s.pc.toNat - shaPtr.toNat
    have rounded : 4 * (off / 4) = off := by omega
    let i : Fin 410 := ⟨off / 4, by omega⟩
    let p := SHAPiece.atWord i
    let b := shaPtr + BitVec.ofNat 64 p.start
    have cover := SHAPiece.covered i
    change p.start ≤ 4 * (off / 4) ∧ 4 * (off / 4) + 4 ≤ p.start + (p.program 0#64).code.length at cover
    rw [rounded] at cover
    have within : shaPtr.toNat + 2352 ≤ 2 ^ 64 := q.shaValid
    have bNat : b.toNat = shaPtr.toNat + p.start := by
      have width : p.start < 2 ^ 64 := by omega
      change (shaPtr + BitVec.ofNat 64 p.start).toNat = _
      rw [BitVec.toNat_add_of_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
      omega
    have below : b.toNat ≤ s.pc.toNat := by omega
    have bAligned := SHAPiece.startAligned p
    apply fetchedPlatform (q.pieces p) (SHAPiece.checked p b) (shaNoExtern p b s.pc) _ _ fetched
    · rw [SHAPiece.staticBase, pos below]
      omega
    · rw [SHAPiece.staticBase, SHAPiece.staticSize, pos below]
      omega

open private keep_instruction from Proofs.Poly1305.ARM64LinkedABI in
private theorem instructionKeeps (op : Instr) (s : State) (safe : platformInstruction op = true) :
    NativeABIFields s (execute op s) := by
  rw [platformInstruction, Bool.or_eq_true] at safe
  rcases safe with proven | nop
  · exact keep_instruction s op proven
  · have e : op = .nop := of_decide_eq_true nop
    subst op
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem platformThroughReplay {profile base s t events} (path : LinkedReplay s events t)
    (q : PlatformImage profile base s.mem) : NativeABIFields s t := by
  induction path with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | @step s out op events image allowed live declared fetched tail ih =>
    have preserve := instructionKeeps op s (staticInstruction q fetched)
    have once : LinkedReplay s [instructionObservation op s] (execute op s) :=
      .step allowed live declared fetched (.nil _ tail.running)
    have next : PlatformImage profile base (execute op s).mem :=
      ⟨once.keepsCode q.expand, fun p => once.keepsCode (q.pieces p), q.shaValid,
        fun p h => q.executable p (by simpa only [linked_keeps_permissions allowed s p] using h)⟩
    have ending := ih next
    exact ⟨ending.platform.trans preserve.platform, ending.vectors.trans preserve.vectors,
      ending.fpsr.trans preserve.fpsr, ending.tls.trans preserve.tls⟩

theorem paddingOffsetFits (i : Fin 7) :
    paddingOffsets[i.val] % 4 = 0 ∧ paddingOffsets[i.val] + 4 ≤ 1640 := by
  fin_cases i <;> decide

open Crypto.Ed25519.Expand (Memory.policy Memory.viewPerm)

private theorem allowedExecute {profile base} (c : Invocation base profile) (p : Word)
    (grant : (c.view.mem.perm p).x = true) :
    c.memory.text.Contains p ∨ c.memory.shaText.Contains p := by
  change ((memoryView c.memory.policy c.cpu.mem).perm p).x = true at grant
  rw [c.memory.viewPerm] at grant
  unfold Crypto.Ed25519.Expand.Memory.policy at grant
  split at grant
  · assumption
  repeat' split at grant
  all_goals contradiction

private theorem paddingLoaded {profile base} (c : Invocation base profile)
    (pad : PaddingBytes (shaBase profile base) c.cpu.mem) (i : Fin 7) :
    (paddingProgram (shaBase profile base + BitVec.ofNat 64 paddingOffsets[i.val])).CodeLoaded c.view.mem := by
  let ptr := shaBase profile base
  let off := paddingOffsets[i.val]
  have bounds := paddingOffsetFits i
  have root : ptr.toNat + 2352 ≤ 2 ^ 64 := c.layout.shaValid
  have width : off < 2 ^ 64 := by omega
  have place : (ptr + BitVec.ofNat 64 off).toNat = ptr.toNat + off := by
    rw [BitVec.toNat_add_of_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
    omega
  have ptrAlign : ptr.toNat % 4 = 0 := (codeLoaded_iff.mp c.shaCode.wrapper).1
  apply codeLoaded_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · change (ptr + BitVec.ofNat 64 off).toNat % 4 = 0
    rw [place]
    omega
  · change (ptr + BitVec.ofNat 64 off).toNat + 4 ≤ 2 ^ 64
    rw [place]
    omega
  · intro j fits
    change j < 4 at fits
    rw [show (paddingProgram (ptr + BitVec.ofNat 64 off)).base = ptr + BitVec.ofNat 64 off from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    let p := ptr + BitVec.ofNat 64 (off + j)
    have valid : c.memory.shaText.Valid := by change ptr.toNat + 1640 ≤ 2 ^ 64; omega
    have inside := caller_region_contains_offset c.memory.shaText valid (off + j)
      (by change off + j < 1640; omega)
    have perms : c.memory.policy p = some .rx := by
      unfold Crypto.Ed25519.Expand.Memory.policy
      exact if_pos (.inr inside)
    have rx : c.view.mem.perm p = some .rx := by
      change (memoryView c.memory.policy c.cpu.mem).perm p = some .rx
      rw [c.memory.viewPerm, perms]
    have stable : c.view.mem.isLazyFree p = false := by
      change (memoryView c.memory.policy c.cpu.mem).isLazyFree p = false
      simp only [memoryView, Arm64.Memory.ofFn, Arm64.Memory.isLazyFree, perms]
      rfl
    exact ⟨pad i ⟨j, fits⟩, rx, stable⟩

theorem platformImage {profile base} (c : Invocation base profile)
    (pad : PaddingBytes (shaBase profile base) c.cpu.mem) : PlatformImage profile base c.view.mem := by
  refine ⟨c.code, ?_, c.layout.shaValid, allowedExecute c⟩
  intro item
  cases item with
  | oneShot => simpa only [SHAPiece.program, SHAPiece.start, BitVec.add_zero] using c.shaCode.wrapper
  | init => exact c.shaCode.init
  | update => exact c.shaCode.update
  | final => exact c.shaCode.final
  | blocks => exact c.shaCode.blocks
  | padding i => exact paddingLoaded c pad i

#print axioms platformThroughReplay
#print axioms platformImage

open Crypto.SHA512Final.ARM64 (framed_schedule)
open Crypto.Ed25519.Expand.ARM64 (NativeResult MatchedResult specification)

theorem platformFromProjection {s t : State} (same : CPUProjection t = CPUProjection s) :
    NativeABIFields s t := by
  have r (g : Reg) : t.readReg64 g = s.readReg64 g := by
    rw [← projection_read64 t, same, projection_read64]
  have vectors := congrArg State.vregs same
  have fpsr := congrArg State.fpsr same
  have tls := congrArg State.tpidrEl0 same
  exact ⟨r .x18, vectors, fpsr, tls⟩

open private scheduled_actual ordinary_abi_of_projection from Proofs.SHA512OneShot.ARM64Observed in
set_option maxRecDepth 10000 in
theorem lift_native_platform {base profile} (c : Invocation base profile) (env : c.env)
    (pad : PaddingBytes (shaBase profile base) c.cpu.mem)
    {viewOut events} (p : LinkedReplay c.view events viewOut) (result : MatchedResult c.view viewOut c.seed) :
    ∃ out, (specification profile).scheduled c env events out ∧ NativeResult c out ∧ NativeABIFields c.cpu out := by
  have projection : CPUProjection c.view = CPUProjection c.cpu := by
    have project (s : State) (m : Arm64.Memory) : CPUProjection (s.setMem m) = CPUProjection s := by cases s; rfl
    exact project _ _
  obtain ⟨out, steps, registers, cells, preserved⟩ := scheduled_actual c.memory.stable
    (c.memory.scoped c.layout) p (c.memory.scoped c.layout c.cpu.mem) env 0 c.cpu projection
    (fun _ _ => rfl) c.grants
  have physical := platformFromProjection registers.symm
  have serial := platformThroughReplay p (platformImage c pad)
  have initial := platformFromProjection projection
  have fields : NativeABIFields c.cpu out :=
    ⟨physical.platform.trans (serial.platform.trans initial.platform),
      physical.vectors.trans (serial.vectors.trans initial.vectors),
      physical.fpsr.trans (serial.fpsr.trans initial.fpsr),
      physical.tls.trans (serial.tls.trans initial.tls)⟩
  have abi := ordinary_abi_of_projection projection registers result.abi
  have outputData (j : Nat) (fits : j < 64) :
      out.mem.read8 (c.cpu.readReg64 .x1 + BitVec.ofNat 64 j) =
        viewOut.mem.read8 (c.cpu.readReg64 .x1 + BitVec.ofNat 64 j) :=
    (read8_of_cell _ (cells _ (.inr (.inl
      (caller_region_contains_offset c.memory.output c.layout.outputValid j fits))))).symm
  exact ⟨out, framed_schedule steps, ⟨abi, fields.vectors,
    fun i => (outputData i.val (by have := i.isLt; omega)).trans (result.scalar i),
    fun i => (outputData (32 + i.val) (by have := i.isLt; omega)).trans (result.noncePrefix i),
    fun p h => preserved p h (c.memory.noSharedWrite c.layout p h)⟩, fields⟩

#print axioms lift_native_platform

end Crypto.Ed25519.Sign.ARM64.Expander
