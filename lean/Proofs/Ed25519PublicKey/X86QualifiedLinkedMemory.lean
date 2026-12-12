import Proofs.Ed25519PublicKey.X86QualifiedWrapper

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.SHA512Blocks.X86_64.Caller (LinkedImage)
open Crypto.SHA512CallerRebindImage.X86_64 (entry init update final)

private theorem loadedTransfer {s out : Cpu} {addr : Val} {code : List (Array UInt8)}
    (source : loaded code addr s)
    (same : ∀ j < byteLength code, out.mem.read (addr + BitVec.ofNat 64 j) = s.mem.read (addr + BitVec.ofNat 64 j)) :
    loaded code addr out := fun j fit => (congrArg UInt8.ofBitVec (same j fit)).trans (source j fit)

theorem readWordIn {m n : Mem} (region : Region) (valid : region.Valid) (off : Nat) (fit : off + 8 ≤ region.bytes)
    (same : ∀ p, region.Contains p → m.read p = n.read p) :
    m.readSize .q (region.base + BitVec.ofNat 64 off) = n.readSize .q (region.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64 m, byteView_read64 n]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have byte := same _ (caller_region_contains_offset region valid (off + i.val) (by have := i.isLt; omega))
  simp only [byteView, Arm64.Memory.ofFn, byte]

private theorem shaTransfer {s out : Cpu} {addr : Val} (source : LinkedImage addr s)
    (valid : (⟨addr, 2624⟩ : Region).Valid)
    (same : ∀ p, (⟨addr, 2624⟩ : Region).Contains p → out.mem.read p = s.mem.read p) :
    LinkedImage addr out := by
  have code (off : Nat) {image} (fit : off + byteLength image ≤ 2624)
      (located : loaded image (addr + BitVec.ofNat 64 off) s) :
      loaded image (addr + BitVec.ofNat 64 off) out := by
    apply loadedTransfer located
    intro j bound
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (caller_region_contains_offset (⟨addr, 2624⟩ : Region) valid _ (by change off + j < 2624; omega))
  have word (off : Nat) (fit : off + 8 ≤ 2624) :
      out.mem.readSize .q (addr + BitVec.ofNat 64 off) = s.mem.readSize .q (addr + BitVec.ofNat 64 off) :=
    readWordIn (⟨addr, 2624⟩ : Region) valid off fit same
  refine ⟨?_, code 80 (by decide +kernel) source.initCode, code 176 (by decide +kernel) source.stream,
    code 496 (by decide +kernel) source.finish, code 784 (by decide +kernel) source.compress, ?_, ?_⟩
  · have zero : addr + BitVec.ofNat 64 0 = addr := BitVec.add_zero _
    exact zero ▸ code 0 (by decide +kernel) (zero.symm ▸ source.wrapper)
  · intro i
    have fit : 2560 + 8 * i.val + 8 ≤ 2624 := by have := i.isLt; omega
    have bytes := word (2560 + 8 * i.val) fit
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at bytes
    exact bytes.trans (source.initial i)
  · intro i
    have fit : 1920 + 8 * i.val + 8 ≤ 2624 := by have := i.isLt; omega
    have bytes := word (1920 + 8 * i.val) fit
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at bytes
    exact bytes.trans (source.constants i)

theorem ExpandText.advance {profile base auth root} {env : Environment (scope profile base root)}
    {tick s events out} (linked : ExpandText profile base s auth)
    (ran : Scheduled profile base auth env tick s events out)
    (layout : Layout profile base root auth) : ExpandText profile base out auth := by
  have inExpand (p : Val) (h : (Expand.X86_64.rootImage profile (expandBase base)).Contains p) :
      (scope profile base root).shared p := .inr (.inr (.inr (.inr (.inl h))))
  have inSHA (p : Val) (h : (Expand.X86_64.shaImage profile (expandBase base)).Contains p) :
      (scope profile base root).shared p := .inr (.inr (.inr (.inr (.inr (.inl h)))))
  refine ⟨linked.rootRegion, linked.shaRegion, linked.rootExec, linked.shaExec, linked.shaRead,
    linked.returnCanonical, ?_, ?_⟩
  · exact loadedTransfer linked.rootCode (fun j fit => ran.keepsShared layout
      (inExpand _ (caller_region_contains_offset (Expand.X86_64.rootImage profile (expandBase base))
        linked.rootRegion j fit)))
  · exact shaTransfer linked.shaCode linked.shaRegion (fun p h => ran.keepsShared layout (inSHA p h))

theorem MultiplierText.advance {profile base auth root} {env : Environment (scope profile base root)}
    {tick s events out} (linked : MultiplierText (mulBase base) s auth)
    (ran : Scheduled profile base auth env tick s events out)
    (layout : Layout profile base root auth) : MultiplierText (mulBase base) out auth := by
  have text (p : Val) (h : PointMul.X86_64.textFootprint (mulBase base) p) :
      out.mem.read p = s.mem.read p := ran.keepsShared layout
    (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  refine ⟨⟨loadedTransfer linked.text.wrapper (fun j h => text _ (.inl ⟨j, h, rfl⟩)),
    loadedTransfer linked.text.add (fun j h => text _ (.inr (.inl ⟨j, h, rfl⟩))),
    loadedTransfer linked.text.double (fun j h => text _ (.inr (.inr (.inl ⟨j, h, rfl⟩)))),
    fun op => loadedTransfer (linked.text.addField op)
      (fun j h => text _ (.inr (.inr (.inr (.inl ⟨op, j, h, rfl⟩))))),
    fun op => loadedTransfer (linked.text.doubleField op)
      (fun j h => text _ (.inr (.inr (.inr (.inr ⟨op, j, h, rfl⟩)))))⟩,
    linked.exec, linked.wrapper, linked.add, linked.double, linked.addField, linked.doubleField,
    linked.coeff, linked.addAligned, linked.coeffRead, ?_⟩
  intro i
  have h := caller_region_contains_offset _ linked.coeff i.val i.isLt
  exact (congrArg UInt8.ofBitVec (ran.keepsShared layout
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))).trans (linked.coeffLoaded i)

open PointEncode.X86_64 (encoderRegion exponentRegion powerBase multiplyBase freezeBase)
open Crypto.X25519.Add.X86_64 (memoryWords)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000 in
theorem EncoderText.advance {profile base auth root} {env : Environment (scope profile base root)}
    {tick s events out} (linked : EncoderText (encodeBase base) s auth)
    (ran : Scheduled profile base auth env tick s events out)
    (layout : Layout profile base root auth) : EncoderText (encodeBase base) out auth := by
  have shared (p : Val) (h : encodeShared base p) : out.mem.read p = s.mem.read p :=
    ran.keepsShared layout (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))
  have root (j : Nat) (h : j < byteLength PointEncode.X86_64.encodeImage) :=
    shared _ (.inl (caller_region_contains_offset (encoderRegion (encodeBase base)) linked.rootValid j h))
  have power (j : Nat) (h : j < byteLength FePow.X86_64.instructions) :=
    shared _ (.inr (.inl (caller_region_contains_offset
      (FePow.X86_64.wrapperArea (powerBase (encodeBase base))) linked.powerValid j h)))
  have multiply (j : Nat) (h : j < byteLength FePow.X86_64.childInstructions) :=
    shared _ (.inr (.inr (.inl (caller_region_contains_offset
      (FePow.X86_64.multiplierArea (powerBase (encodeBase base))) linked.multiplyValid j h))))
  have freeze (j : Nat) (h : j < byteLength Freeze.x86Instructions) :=
    shared _ (.inr (.inr (.inr (.inl (caller_region_contains_offset
      (⟨freezeBase (encodeBase base), byteLength Freeze.x86Instructions⟩ : Region) linked.freezeValid j h)))))
  have exponent := FePow.X86_64.field_eq_of_bytes out s (exponentRegion (encodeBase base)).base
    (fun i => shared _ (.inr (.inr (.inr (.inr
      (caller_region_contains_offset (exponentRegion (encodeBase base)) linked.exponentValid i.val i.isLt))))))
  have p : (FePow.X86_64.multiplierArea (powerBase (encodeBase base))).base = multiplyBase (encodeBase base) := by
    unfold FePow.X86_64.multiplierArea multiplyBase powerBase
    rw [BitVec.add_assoc]
    congr 1 <;> decide +kernel
  refine ⟨loadedTransfer linked.root root, linked.rootExec,
    loadedTransfer linked.power power, linked.powerExec,
    loadedTransfer linked.multiply (fun j h => by rw [← p]; exact multiply j h), linked.multiplyExec,
    loadedTransfer linked.freeze freeze, linked.freezeExec,
    linked.rootValid, linked.powerValid, linked.multiplyValid, linked.freezeValid,
    linked.exponentValid, linked.exponentRead, linked.exponentAligned, exponent.trans linked.exponent⟩

end Crypto.Ed25519.PublicKey.X86_64.Qualified
