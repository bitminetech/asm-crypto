import Proofs.KzgCellChallenge.X86HashPath
import Proofs.KzgCellChallenge.X86DigestEntry

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.X86_64

open Crypto.Kzg.Challenge.X86_64 (word_frame)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.FrFromDigest (digestAt)

structure FullInvocation (image : Image) (base : Val) extends Invocation image base where
  digestImage : Digest.Loaded (callTarget image base false) cpu
  radixAlign : (Crypto.Kzg.FrFromDigest.X86_64.radixRegion (callTarget image base false)).base.toNat % 8 = 0
  poolAlign : (Crypto.Kzg.FrFromDigest.X86_64.constantsRegion (callTarget image base false)).base.toNat % 8 = 0

private theorem hash_readonly {image : Image} {base : Val} {c : Invocation image base}
    {wrapper trace : List Event} {ready inner out : Cpu} (h : NativeHashLinked c ready inner out wrapper trace)
    (p : Val) (shared : c.scope.shared p) :
    out.mem.read p = c.cpu.mem.read p := by
  obtain ⟨r, member, hit⟩ := shared
  have w : (c.args.work (c.cpu.regs.get .rdx)) ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [exclusive]
  have f : frame c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ f)
  have noW : ¬((c.args.work (c.cpu.regs.get .rdx))).Contains p := fun k => c.geometry.readWrite _ w _ member p ⟨k, hit⟩
  have noF : ¬(frame c.cpu).Contains p := fun k => c.geometry.readWrite _ f _ member p ⟨k, hit⟩
  have noS : ¬(nestedStack c.cpu).Contains p := fun k => noF (nested_inside c p k)
  exact (h.frame p noW noS).trans (framed_safe c p noF)

private theorem digest_loaded {image : Image} {base : Val} (c : FullInvocation image base) (out : Cpu)
    (same : ∀ p, c.scope.shared p → out.mem.read p = c.cpu.mem.read p) :
    Digest.Loaded (callTarget image base false) out := by
  let d := callTarget image base false
  let r := Crypto.Kzg.FrFromDigest.X86_64.radixRegion d
  let k := Crypto.Kzg.FrFromDigest.X86_64.constantsRegion d
  have dr : r ∈ shared c.request (codeRegions image base c.cpu) := by simp [r, d, shared, codeRegions, executableRegions, callTarget]
  have dp : k ∈ shared c.request (codeRegions image base c.cpu) := by simp [k, d, shared, codeRegions, executableRegions, callTarget]
  have read (r : Region) (member : r ∈ shared c.request (codeRegions image base c.cpu))
      (off : Nat) (fits : off + 8 ≤ r.bytes) :
      out.mem.readSize .q (r.base + BitVec.ofNat 64 off) =
        c.cpu.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
    apply word_frame
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ ⟨_, member, caller_region_contains_offset r (c.geometry.valid _ (List.mem_append_left _ member)) _
      (by omega)⟩
  have rad : readLimbs out.mem r.base = readLimbs c.cpu.mem r.base := by
    have zero := read r dr 0 (by change _ ≤ 32; decide)
    simp only [BitVec.add_zero] at zero
    unfold readLimbs
    simp only [← Crypto.X86_64.byteView_read64]
    rw [zero, read r dr 8 (by change _ ≤ 32; decide), read r dr 16 (by change _ ≤ 32; decide),
      read r dr 24 (by change _ ≤ 32; decide)]
  have pool (off : Nat) (fits : off + 8 ≤ 40) :
      Crypto.Kzg.FrMul.X86_64.constantWord out (Crypto.Kzg.FrFromDigest.X86_64.multiplyBase d) off =
        Crypto.Kzg.FrMul.X86_64.constantWord c.cpu (Crypto.Kzg.FrFromDigest.X86_64.multiplyBase d) off := by
    have exactWord := read k dp off fits
    simpa only [k, Crypto.Kzg.FrFromDigest.X86_64.constantsRegion, Crypto.Kzg.FrMul.X86_64.poolRegion,
      Crypto.Kzg.FrMul.X86_64.constantWord, BitVec.ofNat_add, BitVec.add_assoc] using exactWord
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    let region := Crypto.Kzg.FrFromDigest.X86_64.codeRegion d
    have mem : region ∈ shared c.request (codeRegions image base c.cpu) := by simp [region, d, shared, codeRegions, executableRegions, callTarget]
    have hit := caller_region_contains_offset region (c.geometry.valid _ (List.mem_append_left _ mem)) i hi
    exact (congrArg UInt8.ofBitVec (same _ ⟨_, mem, hit⟩)).trans (c.digestImage.code i hi)
  · intro i hi
    let region := Crypto.Kzg.FrFromDigest.X86_64.multiplyCodeRegion d
    have mem : region ∈ shared c.request (codeRegions image base c.cpu) := by simp [region, d, shared, codeRegions, executableRegions, callTarget]
    have hit := caller_region_contains_offset region (c.geometry.valid _ (List.mem_append_left _ mem)) i hi
    exact (congrArg UInt8.ofBitVec (same _ ⟨_, mem, hit⟩)).trans (c.digestImage.multiply i hi)
  · exact (congrArg _ rad).trans c.digestImage.radix
  · unfold Crypto.Kzg.FrMul.X86_64.correctionConstants
    rw [pool 0 (by decide), pool 8 (by decide), pool 16 (by decide), pool 24 (by decide)]
    exact c.digestImage.modulus
  · exact (pool 32 (by decide)).trans c.digestImage.inverse

structure DigestPath {image : Image} {base : Val} (c : FullInvocation image base)
    {head sha : List Event} {ready shaEntry hashed : Cpu}
    (h : NativeHashLinked c.toInvocation ready shaEntry hashed head sha)
    (call : Digest.ChildInvocation (callTarget image base false))
    (edge body : List Event) (out : Cpu) : Prop where
  linked : LinkedReplay (family image base) c.authority hashed edge call.cpu
  shape : edge = eventsFor (callMoves false) hashed ++ callEvents image false (callPrepared false hashed)
  abi : Digest.ABI c.args c.cpu call.cpu
  returnSlot : call.cpu.mem.readSize .q (call.cpu.regs.get .rsp) = base + 284#64
  native : Crypto.Kzg.Challenge.X86_64.Digest.Execution call body
  outputState : out = Crypto.Kzg.FrFromDigest.X86_64.finished call.cpu
  value : toLE 32 (readLimbs out.mem (resultRegion c.cpu).base).value = referenceBytes c.args.commitments c.args.entries
  returned : out.rip = base + 284#64
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  live : out.ms = none
  authority : Crypto.HMACSHA256.X86_64.ScopedAuthority c.scope call.serialAuthority
  frame : ∀ p, ¬((c.args.work (c.cpu.regs.get .rdx))).Contains p → ¬(nestedStack c.cpu).Contains p →
    ¬(resultRegion c.cpu).Contains p → out.mem.read p = (framed c.cpu).mem.read p

private theorem wrapper_after_hash {image : Image} {base : Val} {c : Invocation image base}
    {wrapper trace : List Event} {ready inner out : Cpu} (h : NativeHashLinked c ready inner out wrapper trace) :
    loaded (chunks image) base out := by
  intro i hi
  have mem : codeRegion image base ∈ shared c.request (codeRegions image base c.cpu) := by simp [shared, codeRegions, executableRegions]
  have hit := caller_region_contains_offset (codeRegion image base) (c.geometry.valid _ (List.mem_append_left _ mem)) i hi
  exact (congrArg UInt8.ofBitVec (hash_readonly h _ ⟨_, mem, hit⟩)).trans (c.loaded i hi)

set_option maxHeartbeats 6500000 in
theorem runs_digest {image : Image} {base : Val} (c : FullInvocation image base)
    {head sha : List Event} {ready shaEntry hashed : Cpu}
    (h : NativeHashLinked c.toInvocation ready shaEntry hashed head sha) :
    ∃ call edge body out, DigestPath c h call edge body out := by
  let original := c.toInvocation
  let text := original.wrapper_authority
  have hashLive : hashed.ms = none := (h.path.result h.abi).live
  obtain ⟨start, first, shape⟩ := prepared_call original false h.returned hashLive (wrapper_after_hash h)
  let args := callPrepared false hashed
  have effect : args = {hashed with regs := callBank false hashed, rip := hashed.rip + 6#64} :=
    call_prepared_effect false hashed hashLive
  have atCall : args.rip = base + BitVec.ofNat 64 (callOffset false) := by
    rw [effect, h.returned, BitVec.add_assoc]
    rfl
  have stack : args.regs.get .rsp = c.cpu.regs.get .rsp - 56#64 := by
    rw [effect]
    simpa [callBank, Regs.get_set_ne] using h.stack
  have live : args.ms = none := (congrArg Cpu.ms effect).trans hashLive
  have mem : args.mem = hashed.mem := by rw [effect]
  have branch := edge_path original false args atCall stack live (first.keeps_code text (wrapper_after_hash h))
  have linked := first.append branch
  let entry := called image base false args
  have regs := call_registers image base false args
  have abi : Digest.ABI c.args c.cpu entry := by
    refine ⟨?_, ?_, ?_⟩
    · rw [regs.2.1 .rsi (by decide), effect]
      simpa [callBank, Regs.get_set_ne, Regs.get_set_same] using h.result
    · rw [regs.2.1 .rdi (by decide), effect]
      simpa [callBank, Regs.get_set_ne, Regs.get_set_same] using h.cursor
    · rw [regs.1, stack, BitVec.sub_sub]
      rfl
  have slot : entry.mem.readSize .q (entry.regs.get .rsp) = base + 284#64 := by
    rw [show entry.mem.readSize .q (entry.regs.get .rsp) = args.rip + 5#64 from return_slot image base false args,
      atCall, BitVec.add_assoc]
    rfl
  have returnCan : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true := by
    rw [slot]
    exact canonical_text original (off := 284) (by decide)
  have previous (p : Val) (share : original.scope.shared p) : entry.mem.read p = c.cpu.mem.read p := by
    have outside : ¬(nestedStack c.cpu).Contains p := by
      obtain ⟨r, member, hit⟩ := share
      have frameMember : frame c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) :=
        by simp [exclusive]
      exact fun there => c.geometry.readWrite _ frameMember _ member p ⟨nested_inside original p there, hit⟩
    exact (push_frame original false args stack p outside).trans
      ((congrArg (fun m => m.read p) mem).trans (hash_readonly h p share))
  let call := Digest.invocation original entry abi regs.2.2.2.1 (regs.2.2.2.2.trans live)
    (digest_loaded c entry previous) returnCan c.radixAlign c.poolAlign
  obtain ⟨body, ran⟩ := Crypto.Kzg.Challenge.X86_64.Digest.execute call
  have digest : digestAt (byteView entry.mem) (entry.regs.get .rdi) = (Crypto.Reference.sha256 c.args.sha).2 := by
    rw [abi.input, ← h.digest]
    apply Vector.ext
    intro i hi
    let p := (c.args.digest (c.cpu.regs.get .rdx)).base + BitVec.ofNat 64 i
    have here : (c.args.digest (c.cpu.regs.get .rdx)).Contains p :=
      caller_region_contains_offset _ (digest_valid (work_valid original)) _ hi
    have inside := digest_inside (work_valid original) p here
    have away : ¬(nestedStack c.cpu).Contains p :=
      fun hit => c.geometry.workStack p ⟨inside, nested_inside original p hit⟩
    have keep := (push_frame original false args stack p away).trans (congrArg (fun m => m.read p) mem)
    simpa [digestAt, _root_.AES128GHASH.RV64.octets, Crypto.X86_64.byteView_read, p] using congrArg UInt8.ofBitVec keep
  have value := ran.result.value
  change toLE 32 (readLimbs (Crypto.Kzg.FrFromDigest.X86_64.finished call.cpu).mem (entry.regs.get .rsi)).value =
    Crypto.Kzg.FrFromDigest.referenceBytes (digestAt (byteView entry.mem) (entry.regs.get .rdi)) at value
  rw [abi.output, digest] at value
  change _ = Crypto.Kzg.FrFromDigest.referenceBytes
    (Crypto.Reference.sha256 (message c.args.commitments c.args.entries)).2 at value
  rw [digest_call_result _ _ c.geometry.shaLength] at value
  refine ⟨call, _, body, _, linked, by rw [shape], abi, slot, ran, rfl, value, ran.result.pc.trans slot, ?_, ran.result.live, ?_, ?_⟩
  · rw [ran.result.stack]
    change entry.regs.get .rsp + 8#64 = _
    rw [abi.stack]
    bv_omega
  · exact ⟨fun p held => c.grants.read p held.1.1, fun p held => c.grants.write p held.1.1,
      fun p held => c.grants.exec p held.1.1⟩
  · intro p noWork noStack noOutput
    have narrow : ¬call.authority.writable p := by
      intro allowed
      have only : (Digest.subScope (callTarget image base false) entry).exclusive p := allowed.2
      rcases only with child | output
      · apply noStack
        have frameMember : frame c.cpu ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) :=
          by simp [exclusive]
        have valid := c.geometry.valid _ (List.mem_append_right _ frameMember)
        have nested := regionSlice_valid (frame c.cpu) 0 512 valid (by change 512 ≤ 568; decide)
        have privatePart : Crypto.Kzg.FrFromDigest.X86_64.ownedStack entry = regionSlice (nestedStack c.cpu) 368 136 := by
          change (⟨entry.regs.get .rsp - 136#64, 136⟩ : Region) =
            ⟨c.cpu.regs.get .rsp - 568#64 + 0#64 + 368#64, 136⟩
          rw [abi.stack]
          congr 1
          bv_omega
        rw [privatePart] at child
        exact regionSlice_inside _ _ _ nested (by change 368 + 136 ≤ 512; decide) _ child
      · have eq : Crypto.Kzg.FrFromDigest.X86_64.outputRegion entry = resultRegion c.cpu :=
          congrArg (fun address : Val => (⟨address, 32⟩ : Region)) abi.output
        exact noOutput (eq ▸ output)
    exact (ran.linked.keeps_unwritable p (fun grant => narrow grant.1)).trans
      ((push_frame original false args stack p noStack).trans
        ((congrArg (fun m => m.read p) mem).trans (h.frame p noWork noStack)))

end Crypto.Kzg.CellChallenge.X86_64
