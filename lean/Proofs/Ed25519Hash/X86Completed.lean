import Proofs.Ed25519Hash.X86Closing

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Update (updateByteList)
open Crypto.Reference.Ed25519HashRFC (reference)
open Crypto.X86_64 (Event savedReg platformState ReportedAccess Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.SHA512Blocks.X86_64.Caller (Routine AuthorityFlows)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure HashResult (s out : Cpu) (prefixBytes message : ByteArray) : Prop where
  live : out.ms = none
  returnPC : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : platformState out = platformState s
  digest : ∀ i : Fin 64, out.mem.read (s.regs.get .rcx + BitVec.ofNat 64 i.val) =
    (reference prefixBytes message).2[i.val].toBitVec

theorem finalCount {bytes : ByteArray} {message : ByteList}
    (fa : initial.count.toNat + (prefixDescriptor bytes).bytes.size < 2^64)
    (ma : (updateByteList initial (prefixDescriptor bytes) fa).2.count.toNat + message.bytes.size < 2^64) :
    (updateByteList (updateByteList initial (prefixDescriptor bytes) fa).2 message ma).2.count.toNat =
      bytes.size + message.bytes.size := by
  rw [show (updateByteList (updateByteList initial (prefixDescriptor bytes) fa).2 message ma).2.count.toNat =
    (Crypto.Reference.SHA512Update.count (updateByteList initial (prefixDescriptor bytes) fa).2 message.bytes.data).toNat from rfl,
    Crypto.Reference.SHA512Update.count_exact _ _ ma, prefixedCount fa]
  rfl

private theorem HashResult.fromReturned {profile base rights s out events value prefixBytes message}
    (r : Returned s out value) (trace : Replay profile base rights s events out)
    (same : (Crypto.Reference.SHA512Final.digestState value).bytes = (reference prefixBytes message).2) :
    HashResult s out prefixBytes message :=
  ⟨r.live, r.pc, r.stack, r.status, r.saved, trace.platform,
    fun i => (r.digest i).trans (congrArg (fun v : Vector UInt8 64 => v[i.val].toBitVec) same)⟩

set_option maxHeartbeats 900000 in
private theorem reference_digest (bytes : ByteArray) (message : ByteList) (short : bytes.size < 128)
    (f : initial.count.toNat + (prefixDescriptor bytes).bytes.size < 2^64)
    (g : (updateByteList initial (prefixDescriptor bytes) f).2.count.toNat + message.bytes.size < 2^64) :
    (Crypto.Reference.SHA512Final.digestState
      (updateByteList (updateByteList initial (prefixDescriptor bytes) f).2 message g).2).bytes =
      (reference bytes message.bytes).2 := by
  unfold updateByteList at g ⊢
  have pair := streaming_agrees bytes.data message.bytes.data short f g
  have digest := congrArg (Prod.snd : Nat × Vector UInt8 64 → Vector UInt8 64) pair
  change (Crypto.Reference.SHA512Final.digestState
    (Crypto.Reference.SHA512Update.update
      (Crypto.Reference.SHA512Update.update initial bytes.data f).2 message.bytes.data g).2).bytes =
      (reference ⟨bytes.data⟩ ⟨message.bytes.data⟩).2 at digest
  exact digest

attribute [local irreducible] updateByteList in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
theorem hash_serial_matched {profile base a b s t words prefixS prefixT m n ex ey}
    (left : StreamingMemory profile base a s words) (right : StreamingMemory profile base b t words)
    (messageS : MessageMemory s a m ex) (messageT : MessageMemory t b n ey)
    (finalS : FinalMemory profile base a s) (finalT : FinalMemory profile base b t)
    (closeS : ReturnMemory profile base a s) (closeT : ReturnMemory profile base b t)
    (sizeS : (prefixS : ByteArray).size = 8 * words) (sizeT : (prefixT : ByteArray).size = 8 * words)
    (bytesS : ∀ i : Fin prefixS.size, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = prefixS[i.val]!.toBitVec)
    (bytesT : ∀ i : Fin prefixT.size, t.mem.read (t.regs.get .rdi + BitVec.ofNat 64 i.val) = prefixT[i.val]!.toBitVec)
    (totalS : prefixS.size + m.bytes.size < 2^64) (totalT : prefixT.size + n.bytes.size < 2^64)
    (canonicalLink : canonical (base + 79#64) = true)
    (wxS : ∀ p, a.executable p → ¬a.writable p) (wxT : ∀ p, b.executable p → ¬b.writable p)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (prefixPtr : s.regs.get .rdi = t.regs.get .rdi)
    (lengthPtr : s.regs.get .rsi = t.regs.get .rsi) (messagePtr : s.regs.get .rdx = t.regs.get .rdx)
    (outputPtr : s.regs.get .rcx = t.regs.get .rcx)
    (offsets : m.offset = n.offset) (lengths : m.bytes.size = n.bytes.size) :
    ∃ ev outS outT, Replay profile base a s ev outS ∧ Replay profile base b t ev outT ∧
      HashResult s outS prefixS m.bytes ∧ HashResult t outT prefixT n.bytes ∧
      ev.length ≤ 13000 * m.bytes.size + 930000 := by
  let fa := prefixFit sizeS left.wordsFit
  let fb := prefixFit sizeT right.wordsFit
  let pa := (updateByteList initial (prefixDescriptor prefixS) fa).2
  let pb := (updateByteList initial (prefixDescriptor prefixT) fb).2
  let ma : pa.count.toNat + m.bytes.size < 2^64 := (congrArg (fun k : Nat => k + m.bytes.size < 2^64) (prefixedCount fa)).mpr totalS
  let mb : pb.count.toNat + n.bytes.size < 2^64 := (congrArg (fun k : Nat => k + n.bytes.size < 2^64) (prefixedCount fb)).mpr totalT
  obtain ⟨front, s1, t1, ls, lt, hs, ht, frontCost⟩ :=
    throughUpdates_matched left right messageS messageT sizeS sizeT bytesS bytesT totalS totalT
      canonicalLink wxS wxT sp prefixPtr lengthPtr messagePtr offsets lengths
  have count := BitVec.eq_of_toNat_eq ((finalCount fa ma).trans
    ((congrArg₂ (· + ·) (sizeS.trans sizeT.symm) lengths).trans (finalCount fb mb).symm))
  obtain ⟨last, s2, t2, fs, ft, lastCost⟩ := finalChild_matched left right finalS finalT hs ht sp outputPtr count
  obtain ⟨tail, outS, outT, es, et, rs, rt, endCost⟩ := close_matched left right closeS closeT fs ft sp
  have l := ls.append es
  have r := lt.append et
  have bound := left.wordsFit
  have ea := reference_digest prefixS m (show prefixS.size < 128 by omega) fa ma
  have eb := reference_digest prefixT n (show prefixT.size < 128 by omega) fb mb
  refine ⟨front ++ tail, outS, outT, l, r, HashResult.fromReturned rs l ea, HashResult.fromReturned rt r eb, ?_⟩
  simp only [List.length_append]
  omega

def hashScope (profile : LinkProfile) (base : Val) (s : Cpu) (words extent : Nat) : BorrowScope where
  shared p := (prefixRegion s words).Contains p ∨ (countRegion s).Contains p ∨
    (⟨s.regs.get .rdx, extent⟩ : Region).Contains p ∨ (callerLink s).Contains p ∨
    (wrapperRegion profile base).Contains p ∨ (shaRegion profile base).Contains p
  exclusive p := (openingFrame s).Contains p ∨ (outputRegion s).Contains p

theorem hashCode {profile base s words extent}
    (wrapper : (wrapperRegion profile base).Valid) (sha : (shaRegion profile base).Valid) :
    ∀ r, ownedCode profile base (hashScope profile base s words extent) r := by
  intro r
  cases r with
  | none =>
    intro i hi
    exact .inl (.inr (.inr (.inr (.inr (.inl (caller_region_contains_offset _ wrapper i hi))))))
  | some r =>
    intro i hi
    have fits : r.offset + r.width ≤ 2624 := by cases r <;> decide +kernel
    refine .inl (.inr (.inr (.inr (.inr (.inr ?_)))))
    rw [Routine.address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ sha _ (by change r.offset + i < 2624; omega)

theorem HashResult.withMemory {profile base s out words extent prefixBytes message memory}
    (r : HashResult s out prefixBytes message)
    (valid : (outputRegion s).Valid)
    (keep : KeepsBorrowed (hashScope profile base s words extent) out.mem.read memory.read) :
    HashResult s {out with mem := memory} prefixBytes message := by
  refine ⟨r.live, r.returnPC, r.stack, r.status, r.saved, r.platform, fun i => ?_⟩
  exact (keep _ (.inr (.inr (caller_region_contains_offset _ valid _ i.isLt)))).trans (r.digest i)

end Crypto.Ed25519.Hash.X86_64
