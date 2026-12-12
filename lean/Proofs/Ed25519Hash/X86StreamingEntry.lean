import Proofs.Ed25519Hash.X86StreamingMemory

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Update.ARM64 (readInput)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_valid)

def wrapperRegion (profile : LinkProfile) (base : Val) : Region :=
  ⟨base, byteLength (image profile).toList⟩

structure StreamingMemory (profile : LinkProfile) (base : Val) (rights : Authority) (s : Cpu) (words : Nat)
    : Prop extends OpeningMemory profile base rights s words where
  initLink : InitLinkMemory profile base rights s
  stackRead : ∀ p, (openingFrame s).Contains p → canonical p = true ∧ rights.readable p
  wrapperValid : (wrapperRegion profile base).Valid
  stackWrapper : (openingFrame s).Disjoint (wrapperRegion profile base)
  updateImage : UpdateCode profile base rights s
  updateTarget : canonical (updateBase profile base) = true

structure UpdateDescriptor (s : Cpu) (stage : Cpu) (desc : Val) (message : ByteList) (extent : Nat) : Prop where
  valid : (⟨desc, extent⟩ : Region).Valid
  aligned : desc.toNat % 8 = 0
  layout : message.WellFormed
  extentFits : extent < 2^64
  fits : message.size ≤ extent
  encoded : EncodedByteList (byteView stage.mem) desc message
  separateScratch : (regionSlice (openingFrame s) 0 768).Disjoint ⟨desc, extent⟩
  separateLink : (regionSlice (openingFrame s) 768 8).Disjoint ⟨desc, extent⟩
  separateCtx : (regionSlice (openingFrame s) 776 200).Disjoint ⟨desc, extent⟩

structure StreamStage (profile : LinkProfile) (base : Val) (s : Cpu) (site : HashCall) (stage : Cpu)
    (value : Input) : Prop where
  stack : stage.regs.get .rsp = s.regs.get .rsp - 328#64
  pc : stage.rip = base + BitVec.ofNat 64 site.argumentOffset
  live : stage.ms = none
  context : readInput (byteView stage.mem) (stage.regs.get .rsp) = value
  outputPtr : stage.regs.get .rbx = s.regs.get .rcx
  messagePtr : stage.regs.get .rbp = s.regs.get .rdx
  outside : ∀ p, ¬(openingFrame s).Contains p → stage.mem.read p = s.mem.read p
  unspilled : ∀ i : Fin 6, 2 ≤ i.val → stage.regs.get (savedReg i) = s.regs.get (savedReg i)
  saved : ∀ p, (savedExtent s).Contains p → stage.mem.read p = (savedMemory s).read p

theorem Initialized.stage {profile base rights s words events}
    (h : Initialized profile base rights s words events) :
    StreamStage profile base s .prefix (initialized profile s words) initial := by
  refine ⟨h.stack, h.pc, h.live, ?_, h.output, h.message, h.outside, h.unspilled, h.saved⟩
  rw [h.stack]
  exact input_eq_of_components _ _ h.context.chain h.context.count h.context.tail

theorem StreamStage.callReady {profile base rights s words site stage value desc}
    (c : StreamingMemory profile base rights s words)
    (h : StreamStage profile base s site stage value) (place : UpdateSite s stage site desc) :
    CallSiteReady profile base rights s stage site := by
  have bytes : loaded (image profile).toList base stage :=
    loaded_kept c.wrapperValid (offset := 0) (BitVec.add_zero _).symm
      (by simp [wrapperRegion]) c.text
      (fun p hit => h.outside p (fun inside => c.stackWrapper p ⟨inside, hit⟩))
  refine ⟨h.pc, h.live, h.stack, bytes, c.toOpeningMemory.code, stackRegion_valid _ _ c.stackSpace,
    c.stackWrite, ?_⟩
  rcases place.isUpdate with rfl | rfl <;> exact c.updateTarget

theorem StreamingMemory.updateData {profile base rights s words stage site desc message extent}
    (c : StreamingMemory profile base rights s words)
    (ready : CallSiteReady profile base rights s stage site)
    (d : UpdateDescriptor s stage desc message extent)
    (readable : ∀ p, (⟨desc, extent⟩ : Region).Contains p → canonical p = true ∧ rights.readable p) :
    UpdateData profile base rights s (site.entry profile stage) desc message extent := by
  refine ⟨ready.frame, c.stackSpace, c.initLink.stackAlign, c.stackRead, fun p h => (c.stackWrite p h).2,
    c.initLink.stackCode, d.valid, d.aligned, readable, ⟨d.separateScratch, d.separateCtx⟩,
    d.extentFits, d.fits, d.layout, ?_⟩
  exact d.encoded.preserved d.layout d.fits d.valid
    (fun p hit => congrArg (fun b => some (none, b)) (ready.outside p
      (fun sameByte => d.separateLink p ⟨sameByte, hit⟩)))

theorem StreamingMemory.updateCode {profile base rights s words stage site value}
    (c : StreamingMemory profile base rights s words)
    (ready : CallSiteReady profile base rights s stage site)
    (h : StreamStage profile base s site stage value) :
    UpdateCode profile base rights (site.entry profile stage) := by
  apply c.updateImage.kept
  intro p hit
  have outside : ¬(openingFrame s).Contains p := fun hp => c.initLink.stackCode p ⟨hp, hit⟩
  refine (ready.outside p (fun sameByte => outside ?_)).trans (h.outside p outside)
  exact regionSlice_inside _ 768 8 ready.frame (by decide : 768 + 8 ≤ 1104) p sameByte

theorem StreamStage.childInput {profile base rights s stage site value}
    (h : StreamStage profile base s site stage value)
    (ready : CallSiteReady profile base rights s stage site) :
    readInput (byteView (site.entry profile stage).mem) ((site.entry profile stage).regs.get .rdi) = value := by
  have slot : (regionSlice (openingFrame s) 776 200).base = stage.regs.get .rsp := by
    rw [h.stack]
    change s.regs.get .rsp - 1104#64 + 776#64 = _
    bv_omega
  have ctx : (⟨stage.regs.get .rsp, 200⟩ : Region) = regionSlice (openingFrame s) 776 200 :=
    congrArg (fun p => (⟨p, 200⟩ : Region)) slot.symm
  have valid := regionSlice_valid _ 776 200 ready.frame (by decide : 776 + 200 ≤ 1104)
  have separate := regionSlices_disjoint _ 768 8 776 200 ready.frame (by decide) (by decide : 776 + 200 ≤ 1104)
  rw [(site.child_effect stage ready.live ready.edge).2.1]
  refine (input_kept (ctx.symm ▸ valid) (fun p hit => ready.outside p (fun both => separate p ⟨both, ctx ▸ hit⟩))).trans h.context

end Crypto.Ed25519.Hash.X86_64
