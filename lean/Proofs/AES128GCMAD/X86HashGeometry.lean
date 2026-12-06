import Proofs.AES128GCMAD.X86ExpansionGeometry
import Proofs.AES128GHASH.X86.CallReplay

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.AES128GCMAE.X86_64 (wrapperStack workspace_address callStack ReadRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion)
open Crypto.Poly1305.X86_64 (callerStack Readable)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open AES128GHASH.X86_64 (yRegion hRegion inputRegion frameRegion linkRegion)

structure HashWindow {base : Val} (call : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = hashBase base
  live : s.ms = none
  stack : s.regs.get .rsp = wrapperStack call.cpu - 8#64
  accum : s.regs.get .rdi = wrapperStack call.cpu + 768#64
  key : s.regs.get .rsi = wrapperStack call.cpu + 704#64
  resume : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  message : ReadRegion call.authority (inputRegion s)
  inputFrame : (frameRegion s).Disjoint (inputRegion s)
  inputAccum : (yRegion s).Disjoint (inputRegion s)

set_option maxRecDepth 11800 in
set_option maxHeartbeats 4200000 in
def hashInvocation {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (window : HashWindow call s) :
    AES128GHASH.X86_64.Invocation (hashBase base) := by
  let scope := AES128GHASH.X86_64.callScope (hashBase base) s
  let narrowed := childAuthority call.authority scope
  have state : yRegion s = regionSlice (callStack call.cpu) 1432 16 := by
    rw [yRegion, window.accum, workspace_address, BitVec.add_assoc]
    rfl
  have key : hRegion s = regionSlice (callStack call.cpu) 1368 16 := by
    rw [hRegion, window.key, workspace_address, BitVec.add_assoc]
    rfl
  have frame : frameRegion s = regionSlice (callStack call.cpu) 584 72 := by
    rw [frameRegion, stackRegion, window.stack, workspace_address]
    simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have link : linkRegion s = regionSlice (callStack call.cpu) 656 8 := by
    rw [linkRegion, window.stack, workspace_address]
    simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have regions (off len : Nat) (fits : off + len ≤ 1536) := stack_slot call off len fits
  have ys := regions 1432 16 (by decide)
  have hs := regions 1368 16 (by decide)
  have fs := regions 584 72 (by decide)
  have ls := regions 656 8 (by decide)
  have disjoint (a n b m : Nat) (order : a + n ≤ b) (within : b + m ≤ 1536) :
      (regionSlice (callStack call.cpu) a n).Disjoint (regionSlice (callStack call.cpu) b m) :=
    regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid order within
  have code := call.imagesAllowed Image.hash
  have noCodeWrite (p : Val) (hit : (AES128GHASH.X86_64.imageRegion (hashBase base)).Contains p) : ¬call.authority.writable p := by
    let i := (p - hashBase base).toNat
    have window : (AES128GHASH.X86_64.imageRegion (hashBase base)).base.toNat ≤ p.toNat := hit.1
    have difference : i = p.toNat - (hashBase base).toNat := BitVec.toNat_sub_of_le (by exact window)
    have fits : i < Crypto.Keccak256.byteLength Image.hash.bytes := by
      rw [difference]
      have last : p.toNat < (hashBase base).toNat + Crypto.Keccak256.byteLength Image.hash.bytes := hit.2
      change (hashBase base).toNat ≤ p.toNat at window
      omega
    have atByte : p = Image.address base Image.hash + BitVec.ofNat 64 i := by
      change p = hashBase base + BitVec.ofNat 64 (p - hashBase base).toNat
      exact (address_reconstruct (hashBase base) p).symm
    rw [atByte]
    exact code.separate _ (code.code i fits).2
  have space : s.regs.get .rsp = call.cpu.regs.get .rsp - 880#64 := by
    rw [window.stack]
    simp [wrapperStack, callerStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have rspNat : (s.regs.get .rsp).toNat = (call.cpu.regs.get .rsp).toNat - 880 := by
    rw [space, BitVec.toNat_sub_of_le]
    · rfl
    · change 880 ≤ (call.cpu.regs.get .rsp).toNat
      have := call.stackAvailable
      omega
  have room : 72 ≤ (s.regs.get .rsp).toNat := by rw [rspNat]; have := call.stackAvailable; omega
  have aligned : (s.regs.get .rsp).toNat % 16 = 8 := by
    rw [rspNat]
    have := call.stackAvailable
    have := call.stackAligned
    omega
  have direction : s.flags.df = false := by
    have same := congrArg (fun v => v.2.2.2.2.2) start.keeps_platform
    exact same.trans call.direction
  refine ⟨s, narrowed, window.pc, window.live, direction,
    (call.images.kept call.imagesAllowed start) .hash, ?_, ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩,
    room, aligned, state ▸ ys.1, key ▸ hs.1, window.message.valid, link ▸ ls.1, window.resume, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p exec writable => code.separate p exec.1 writable.1⟩
    intro i fits
    obtain ⟨canon, fetch⟩ := code.code i fits
    have here := caller_region_contains_offset _ (call.imageValid .hash) i fits
    exact ⟨canon, fetch, .inl (.inr (.inr (.inr here)))⟩
  · rw [state, frame]
    intro p hit
    exact disjoint 584 72 1432 16 (by decide) (by decide) p ⟨hit.2, hit.1⟩
  · intro p owns
    rcases owns with y | stack
    · intro shared
      rcases shared with h | src | ret | text
      · exact disjoint 1368 16 1432 16 (by decide) (by decide) p ⟨key ▸ h, state ▸ y⟩
      · exact window.inputAccum p ⟨y, src⟩
      · exact disjoint 656 8 1432 16 (by decide) (by decide) p ⟨link ▸ ret, state ▸ y⟩
      · exact noCodeWrite p text (call.stackAccess.write _ (ys.2 p (state ▸ y))).2
    · intro shared
      rcases shared with h | src | ret | text
      · exact disjoint 584 72 1368 16 (by decide) (by decide) p ⟨frame ▸ stack, key ▸ h⟩
      · exact window.inputFrame p ⟨stack, src⟩
      · exact disjoint 584 72 656 8 (by decide) (by decide) p ⟨frame ▸ stack, link ▸ ret⟩
      · exact noCodeWrite p text (call.stackAccess.write _ (fs.2 p (frame ▸ stack))).2
  · intro p hit
    obtain ⟨canon, allowed⟩ := call.stackAccess.read _ (ys.2 p (state ▸ hit))
    exact ⟨canon, allowed, .inr (.inl hit)⟩
  · intro p hit
    obtain ⟨canon, allowed⟩ := call.stackAccess.write _ (ys.2 p (state ▸ hit))
    exact ⟨canon, allowed, .inl hit⟩
  · intro p hit
    obtain ⟨canon, allowed⟩ := call.stackAccess.read _ (hs.2 p (key ▸ hit))
    exact ⟨canon, allowed, .inl (.inl hit)⟩
  · intro p hit
    obtain ⟨canon, allowed⟩ := window.message.read _ hit
    exact ⟨canon, allowed, .inl (.inr (.inl hit))⟩
  · intro p hit
    obtain ⟨canon, allowed⟩ := call.stackAccess.read _ (fs.2 p (frame ▸ hit))
    exact ⟨canon, allowed, .inr (.inr hit)⟩
  · intro p hit
    obtain ⟨canon, allowed⟩ := call.stackAccess.write _ (fs.2 p (frame ▸ hit))
    exact ⟨canon, allowed, .inr hit⟩
  · intro p hit
    obtain ⟨canon, allowed⟩ := call.stackAccess.read _ (ls.2 p (link ▸ hit))
    exact ⟨canon, allowed, .inl (.inr (.inr (.inl hit)))⟩

end Crypto.AES128GCMAD.X86_64
