import Proofs.BlsXmd.X86Window

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (NativeSerial SameContext byteView ReportedAccess ScheduledExecution)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsXmd (packet)

variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_aligned)
open Crypto.X86_64 (byteView_read byteView_read64)

variable {w : Region} {sp : Val} {site : HashSite}

open Crypto.X86_64 (frameBase callBorrow callRead_protected codeEnd ImageLoaded)
open Crypto.HMACSHA256.X86_64 (ShaResources establish_sha_entry)

theorem Prepared.slow (p : Prepared c sp w s site a) (win : Window c sp w)
    (ready : Loaded c s) (slow : c.image.accelerated = false) :
    ShaResources c.sha s (packet a) (packet a).size c.auth := by
  have imageLoaded : ImageLoaded c.sha s.mem := by
    simpa only [Context.hashLoaded, hashBytes, slow, Bool.false_eq_true, if_false, ImageLoaded] using ready.sha
  have eq : Crypto.X86_64.imageRegion c.sha = c.hashRegion := by
    simp [Context.hashRegion,hashBytes,slow,Crypto.X86_64.imageRegion]
  have sv : (Crypto.X86_64.stackRegion s).Valid := by
    rw [p.frame];exact stackRegion_valid _ _ win.available
  have iSub (q : Val) (h : (Crypto.X86_64.inputRegion s (packet a).size).Contains q) : w.Contains q := by
    rw [p.src] at h
    exact regionSlice_inside _ _ _ win.valid p.fit.extent _ h
  have oSub (q : Val) (h : (Crypto.X86_64.outputRegion s).Contains q) : w.Contains q := by
    rw [p.dst] at h
    exact regionSlice_inside _ _ _ win.valid p.outBound _ h
  have share (q : Val) (b : (callBorrow c.sha s (packet a).size).shared q) : c.sc.protected q := by
    rcases b with inputHit | shaHit | retHit
    · exact .inr (win.workHeld _ (iSub _ inputHit))
    · exact .inl (win.textHeld _ (eq ▸ shaHit))
    · refine .inr (p.held win q (.inr ?_))
      have rel : (⟨s.regs.get .rsp, 8⟩ : Region) = regionSlice (Crypto.X86_64.stackRegion s) 504 8 := by
        unfold Crypto.X86_64.stackRegion frameBase regionSlice
        exact congrArg (fun a : Val => (⟨a, 8⟩ : Region)) (BitVec.sub_add_cancel (s.regs.get .rsp) 504#64).symm
      rw [rel] at retHit
      exact regionSlice_inside _ _ _ sv (by change _ ≤ 512; decide) q retHit
  have stores (q : Val) (b : (callBorrow c.sha s (packet a).size).exclusive q) : c.sc.exclusive q := by
    rcases b with outputHit | stackHit
    · exact p.held win q (.inl outputHit)
    · refine p.held win q (.inr ?_)
      change (frameBase s).toNat ≤ q.toNat ∧ q.toNat < (frameBase s).toNat + 504 at stackHit
      change (frameBase s).toNat ≤ q.toNat ∧ q.toNat < (frameBase s).toNat + 512
      exact ⟨stackHit.1, by have := stackHit.2; omega⟩
  refine ⟨imageLoaded, (p.space win).1, ?_, ?_, ?_, sv, eq.symm ▸ win.code, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p.input]; exact addr_aligned _ _ win.aligned (by decide)
  · rw [p.src]; exact regionSlice_valid _ _ _ win.valid p.fit.extent
  · rw [p.dst]; exact regionSlice_valid _ _ _ win.valid p.outBound
  · rw [p.frame]; exact fun q v => win.workStack q ⟨iSub q v.1,v.2⟩
  · rw [eq,p.frame]; exact fun q v => win.stackCode q ⟨v.2,v.1⟩
  · rw [p.frame]; exact fun q v => win.workStack q ⟨oSub q v.2,v.1⟩
  · rw [eq]; exact fun q v => win.workCode q ⟨oSub q v.2,v.1⟩
  · rw [p.src,p.dst]
    exact fun q v => regionSlices_disjoint w _ _ _ _ win.valid (out_position site).2 p.fit.extent q ⟨v.2,v.1⟩
  · rw [eq];exact fun q hit => c.canonicalData q (.inl (win.textHeld q hit))
  · exact fun q hit => c.canonicalData q (hit.elim (share q) fun owned => .inr (stores q owned))
  · exact fun q hit => c.readable q ((callRead_protected hit).elim (share q) fun owned => .inr (stores q owned))
  · exact fun q hit => c.writable q (stores q hit)
  · intro i hi
    apply ready.exec
    simp only [hashBytes,slow,Bool.false_eq_true,if_false]
    exact hi.trans_le (show codeEnd ≤ Crypto.X86_64.image.size by decide +kernel)

theorem Prepared.scalar (p : Prepared c sp w s site a) (win : Window c sp w)
    (ready : Loaded c s) (slow : c.image.accelerated = false) :
    ∃ out log, HashRun c a s out log ∧ digestAt (byteView out.mem) (s.regs.get .rsi) =
      (Crypto.Reference.sha256 (packet a)).2 := by
  have entry := establish_sha_entry p.fit.layout (Nat.le_refl _) p.size p.fit.bounded
    p.encoded (p.slow win ready slow) p.pc p.live p.ret
  obtain ⟨out,ran⟩ := Crypto.X86_64.sha256_native_serial entry
  exact ⟨out,_,.scalar slow ran,Crypto.Kzg.Challenge.digest_matches _ _ _ ran.result.digest⟩

#print axioms Prepared.slow
#print axioms Prepared.scalar

end Crypto.BlsXmd.X86_64
