import Proofs.KzgChallenge.X86HashPath
import Proofs.KzgChallenge.X86DigestEntry

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.X86_64

open Crypto.HMACSHA256.X86_64 (rangeEvents)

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
    {wrapper trace : List Event} {ready inner out : Cpu} (h : HashPath c wrapper trace ready inner out)
    (p : Val) (shared : (scope image base c.cpu).shared p) :
    out.mem.read p = c.cpu.mem.read p := by
  obtain ⟨r, member, hit⟩ := shared
  have w : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have f : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have valid := c.valid _ (List.mem_append_right _ f)
  have noW : ¬(workRegion c.cpu).Contains p := fun k => c.borrow _ w _ member p ⟨k, hit⟩
  have noF : ¬(ownedStack c.cpu).Contains p := fun k => c.borrow _ f _ member p ⟨k, hit⟩
  have noS : ¬(nestedStack c.cpu).Contains p := by
    intro k
    change (ownedStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (ownedStack c.cpu).base.toNat + 512 at k
    apply noF
    change (ownedStack c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (ownedStack c.cpu).base.toNat + 568
    exact ⟨k.1, by have := k.2; omega⟩
  exact (h.frame p noW noS).trans (framed_frame c p noF)

private theorem pushed_away {image : Image} {base : Val} (c : Invocation image base) (args : Cpu)
    (sp : args.regs.get .rsp = c.cpu.regs.get .rsp - 56#64) (p : Val)
    (outside : ¬(ownedStack c.cpu).Contains p) :
    (called image base false args).mem.read p = args.mem.read p := by
  rw [(call_registers image base false args).2.2.1]
  apply store64_outside
  have member : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have valid := c.valid _ (List.mem_append_right _ member)
  have far := caller_outside_delta _ valid p outside
  change 568 ≤ (p - (ownedStack c.cpu).base).toNat at far
  have slot : args.regs.get .rsp - 8#64 = (ownedStack c.cpu).base + BitVec.ofNat 64 504 := by
    change args.regs.get .rsp - 8#64 = c.cpu.regs.get .rsp - 568#64 + BitVec.ofNat 64 504
    rw [sp]
    bv_omega
  rw [slot, copy_offset_distance _ _ _ (by omega)]
  omega

private theorem digest_loaded {image : Image} {base : Val} (c : FullInvocation image base) (out : Cpu)
    (same : ∀ p, (scope image base c.cpu).shared p → out.mem.read p = c.cpu.mem.read p) :
    Digest.Loaded (callTarget image base false) out := by
  let d := callTarget image base false
  let r := Crypto.Kzg.FrFromDigest.X86_64.radixRegion d
  let k := Crypto.Kzg.FrFromDigest.X86_64.constantsRegion d
  have dr : r ∈ sharedRegions image base c.cpu := by simp [r, d, sharedRegions]
  have dp : k ∈ sharedRegions image base c.cpu := by simp [k, d, sharedRegions]
  have read (r : Region) (member : r ∈ sharedRegions image base c.cpu)
      (off : Nat) (fits : off + 8 ≤ r.bytes) :
      out.mem.readSize .q (r.base + BitVec.ofNat 64 off) =
        c.cpu.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
    apply word_frame
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ ⟨_, member, caller_region_contains_offset r (c.valid _ (List.mem_append_left _ member)) _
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
    have mem : region ∈ sharedRegions image base c.cpu := by simp [region, d, sharedRegions]
    have hit := caller_region_contains_offset region (c.valid _ (List.mem_append_left _ mem)) i hi
    exact (congrArg UInt8.ofBitVec (same _ ⟨_, mem, hit⟩)).trans (c.digestImage.code i hi)
  · intro i hi
    let region := Crypto.Kzg.FrFromDigest.X86_64.multiplyCodeRegion d
    have mem : region ∈ sharedRegions image base c.cpu := by simp [region, d, sharedRegions]
    have hit := caller_region_contains_offset region (c.valid _ (List.mem_append_left _ mem)) i hi
    exact (congrArg UInt8.ofBitVec (same _ ⟨_, mem, hit⟩)).trans (c.digestImage.multiply i hi)
  · exact (congrArg _ rad).trans c.digestImage.radix
  · unfold Crypto.Kzg.FrMul.X86_64.correctionConstants
    rw [pool 0 (by decide), pool 8 (by decide), pool 16 (by decide), pool 24 (by decide)]
    exact c.digestImage.modulus
  · exact (pool 32 (by decide)).trans c.digestImage.inverse

structure DigestPath {image : Image} {base : Val} (c : FullInvocation image base)
    {head sha : List Event} {ready shaEntry hashed : Cpu}
    (h : HashPath c.toInvocation head sha ready shaEntry hashed)
    (call : Digest.ChildInvocation (callTarget image base false))
    (edge body : List Event) (out : Cpu) : Prop where
  linked : LinkedReplay (family image base) c.authority hashed edge call.cpu
  shape : edge = rangeEvents digestArguments hashed ++
    callEvents image false (X86.run digestArguments hashed)
  abi : Digest.ABI c.cpu call.cpu
  returnSlot : call.cpu.mem.readSize .q (call.cpu.regs.get .rsp) = base + 162#64
  native : Digest.Execution call body
  outputState : out = Crypto.Kzg.FrFromDigest.X86_64.finished call.cpu
  value : toLE 32 (readLimbs out.mem (resultRegion c.cpu).base).value = referenceBytes c.blob c.commitment
  returned : out.rip = base + 162#64
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  live : out.ms = none
  authority : Crypto.HMACSHA256.X86_64.ScopedAuthority (scope image base c.cpu) call.serialAuthority
  frame : ∀ p, ¬(workRegion c.cpu).Contains p → ¬(nestedStack c.cpu).Contains p →
    ¬(resultRegion c.cpu).Contains p → out.mem.read p = (framed c.cpu).mem.read p

private theorem wrapper_after_hash {image : Image} {base : Val} {c : Invocation image base}
    {wrapper trace : List Event} {ready inner out : Cpu} (h : HashPath c wrapper trace ready inner out) :
    loaded (chunks image) base out := by
  intro i hi
  have mem : codeRegion image base ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have hit := caller_region_contains_offset (codeRegion image base) (c.valid _ (List.mem_append_left _ mem)) i hi
  exact (congrArg UInt8.ofBitVec (hash_readonly h _ ⟨_, mem, hit⟩)).trans (c.loaded i hi)

private theorem pushed_digest_present {image : Image} {base : Val} (c : Invocation image base) (a : Cpu)
    (sp : a.regs.get .rsp = c.cpu.regs.get .rsp - 56#64) :
    digestAt (byteView (called image base false a).mem) (scratchData c.cpu + 131200#64) =
      digestAt (byteView a.mem) (scratchData c.cpu + 131200#64) := by
  apply Vector.ext
  intro i hi
  let p := scratchData c.cpu + 131200#64 + BitVec.ofNat 64 i
  have w : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have valid := c.valid _ (List.mem_append_right _ w)
  have there : (workRegion c.cpu).Contains p := by
    unfold p
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 131200 = (131200#64) from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset (workRegion c.cpu) valid _ (by change _ < 131232; omega)
  have away := pushed_away c a sp p (fun hit => c.stackWork p ⟨hit, there⟩)
  simpa [digestAt, _root_.AES128GHASH.RV64.octets, Crypto.X86_64.byteView_read, p] using congrArg UInt8.ofBitVec away

set_option maxHeartbeats 6500000 in
theorem runs_digest {image : Image} {base : Val} (c : FullInvocation image base)
    {head sha : List Event} {ready shaEntry hashed : Cpu}
    (h : HashPath c.toInvocation head sha ready shaEntry hashed) :
    ∃ call edge body out, DigestPath c h call edge body out := by
  let original := c.toInvocation
  let text := original.wrapper_authority
  have checked := checked_fragment image Fragment.digestArgs
  rw [digest_arguments_decoded] at checked
  obtain ⟨start, first, _, argTrace⟩ := replay_sequence checked h.returns text (wrapper_after_hash h)
    (callee_arguments_ready original hashed false h.returns h.live)
  let args := X86.run digestArguments hashed
  have effect := digest_argument_effect hashed h.live
  have atCall : args.rip = base + BitVec.ofNat 64 (callOffset false) := by
    change (X86.run _ hashed).rip = _
    rw [effect]
    change hashed.rip + 10#64 = _
    rw [h.returns, BitVec.add_assoc]
    rfl
  have stack : args.regs.get .rsp = c.cpu.regs.get .rsp - 56#64 := by
    change (X86.run _ hashed).regs.get .rsp = _
    rw [effect]
    simpa (config := {decide := true}) [Regs.get_set_ne] using h.stack
  have live : args.ms = none := by change (X86.run _ hashed).ms = _; rw [effect]; exact h.live
  have mem : args.mem = hashed.mem := by change (X86.run _ hashed).mem = _; rw [effect]
  have branch := edge_path original false args atCall stack live (first.keeps_code text (wrapper_after_hash h))
  have linked := first.append branch
  let entry := called image base false args
  have regs := call_registers image base false args
  have abi : Digest.ABI c.cpu entry := by
    refine ⟨?_, ?_, ?_⟩
    · rw [regs.2.1 .rsi (by decide)]
      change (X86.run _ hashed).regs.get .rsi = _
      rw [effect]
      simpa (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same] using h.output
    · rw [regs.2.1 .rdi (by decide)]
      change (X86.run _ hashed).regs.get .rdi = _
      rw [effect]
      simp (config := {decide := true}) [h.scratch, Regs.get_set_ne, Regs.get_set_same]
    · rw [regs.1, stack, BitVec.sub_sub]
      rfl
  have slot : entry.mem.readSize .q (entry.regs.get .rsp) = base + 162#64 := by
    rw [return_slot, atCall, BitVec.add_assoc]
    rfl
  have returnCan : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true := by
    rw [slot]
    exact (text.code 162 (by cases image <;> decide +kernel)).1
  have previous (p : Val) (scope : (scope image base c.cpu).shared p) :
      entry.mem.read p = c.cpu.mem.read p := by
    have outside : ¬(ownedStack c.cpu).Contains p := by
      obtain ⟨r, member, hit⟩ := scope
      exact fun there => c.borrow _ (by simp [exclusiveRegions]) _ member p ⟨there, hit⟩
    exact (pushed_away original args stack p outside).trans ((congrArg (fun m => m.read p) mem).trans
      (hash_readonly h p scope))
  let call := Digest.invocation original entry abi regs.2.2.2.1 (regs.2.2.2.2.trans live)
    (digest_loaded c entry previous) returnCan c.radixAlign c.poolAlign
  obtain ⟨body, ran⟩ := Digest.execute call
  have digest : digestAt (byteView entry.mem) (entry.regs.get .rdi) =
      (Crypto.Reference.sha256 (message c.blob c.commitment)).2 := by
    rw [abi.input, pushed_digest_present original args stack, mem]
    exact h.digest
  have value := ran.result.value
  change toLE 32 (readLimbs (Crypto.Kzg.FrFromDigest.X86_64.finished call.cpu).mem (entry.regs.get .rsi)).value =
    Crypto.Kzg.FrFromDigest.referenceBytes (digestAt (byteView entry.mem) (entry.regs.get .rdi)) at value
  rw [abi.output, digest, digest_call_result] at value
  refine ⟨call, _, body, _, linked, by rw [argTrace], abi, slot, ran, rfl, value, ran.result.pc.trans slot, ?_, ran.result.live, ?_, ?_⟩
  · change _ = _
    rw [ran.result.stack]
    change entry.regs.get .rsp + 8#64 = _
    rw [abi.stack]
    bv_omega
  · exact ⟨fun p held => c.grants.read p held.1.1, fun p held => c.grants.write p held.1.1,
      fun p held => c.grants.exec p held.1.1⟩
  · intro p noWork noStack noOutput
    have narrow : ¬call.authority.writable p := by
      intro allowed
      have exclusive : (Digest.subScope (callTarget image base false) entry).exclusive p := allowed.2
      rcases exclusive with stackHit | outHit
      · have d := abi.stack
        have relation : (Crypto.Kzg.FrFromDigest.X86_64.ownedStack entry).base =
            (nestedStack c.cpu).base + BitVec.ofNat 64 368 := by
          change entry.regs.get .rsp - 136#64 = c.cpu.regs.get .rsp - 568#64 + BitVec.ofNat 64 368
          rw [d]
          bv_omega
        have valid : (nestedStack c.cpu).Valid := by
          have sv := c.valid (ownedStack c.cpu) (List.mem_append_right _ (by simp [exclusiveRegions]))
          change (ownedStack c.cpu).base.toNat + 568 ≤ 2 ^ 64 at sv
          change (ownedStack c.cpu).base.toNat + 512 ≤ 2 ^ 64
          omega
        have isSlice : Crypto.Kzg.FrFromDigest.X86_64.ownedStack entry =
            Crypto.HMACSHA256.regionSlice (nestedStack c.cpu) 368 136 :=
          congrArg (fun address : Val => (⟨address,136⟩ : Region)) relation
        exact noStack (Crypto.HMACSHA256.regionSlice_inside _ _ _ valid
          (by change _ ≤ 512; decide) p (isSlice ▸ stackHit))
      · have outRegion : Crypto.Kzg.FrFromDigest.X86_64.outputRegion entry = resultRegion c.cpu :=
          congrArg (fun address : Val => (⟨address,32⟩ : Region)) abi.output
        exact noOutput (outRegion ▸ outHit)
    have noPush : entry.mem.read p = args.mem.read p := by
      rw [regs.2.2.1]
      apply store64_outside
      have valid : (nestedStack c.cpu).Valid := by
        have sv := c.valid (ownedStack c.cpu) (List.mem_append_right _ (by simp [exclusiveRegions]))
        change (ownedStack c.cpu).base.toNat + 568 ≤ 2 ^ 64 at sv
        change (ownedStack c.cpu).base.toNat + 512 ≤ 2 ^ 64
        omega
      have away := caller_outside_delta _ valid p noStack
      change 512 ≤ (p - (nestedStack c.cpu).base).toNat at away
      have address : args.regs.get .rsp - 8#64 = (nestedStack c.cpu).base + BitVec.ofNat 64 504 := by
        change args.regs.get .rsp - 8#64 = c.cpu.regs.get .rsp - 568#64 + BitVec.ofNat 64 504
        rw [stack]
        bv_omega
      rw [address, copy_offset_distance _ _ _ (by omega)]
      omega
    have child := ran.linked.keeps_unwritable p (fun grant => narrow grant.1)
    exact child.trans (noPush.trans ((congrArg (fun m => m.read p) mem).trans (h.frame p noWork noStack)))

end Crypto.Kzg.Challenge.X86_64
