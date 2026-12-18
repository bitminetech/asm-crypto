import Proofs.BlsXmd.X86Path
import Proofs.BlsXmd.ARMWindow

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

inductive HashSite where
  | dst | seed | block
  deriving DecidableEq

def HashSite.outOff : HashSite → Nat
  | .dst => 72
  | .seed => 8
  | .block => 40

theorem out_position (site : HashSite) : site.outOff % 8 = 0 ∧ site.outOff+32 ≤ 344 := by
  cases site <;> decide

structure Window (c : Context) (sp : Val) (work : Region) : Prop where
  aligned : work.base.toNat % 8 = 0
  valid : work.Valid
  available : 512 ≤ sp.toNat
  stack : sp.toNat % 16 = 0
  base : c.base.toNat % 16 = 0
  code : c.hashRegion.Valid
  workStack : work.Disjoint (stackRegion sp 512)
  workCode : work.Disjoint c.hashRegion
  stackCode : (stackRegion sp 512).Disjoint c.hashRegion
  textHeld : ∀ p, c.hashRegion.Contains p → c.sc.shared p
  workHeld : ∀ p, work.Contains p → c.sc.exclusive p
  stackHeld : ∀ p, (stackRegion sp 512).Contains p → c.sc.exclusive p

structure Prepared (c : Context) (sp : Val) (w : Region) (s : Cpu) (site : HashSite)
    (a : ByteArray) : Prop where
  fit : Fits w.bytes a
  stack : s.regs.get .rsp = sp - 8#64
  input : s.regs.get .rdi = addr w.base 344
  output : s.regs.get .rsi = addr w.base site.outOff
  encoded : EncodedByteList (byteView s.mem) (s.regs.get .rdi) (packet a)
  pc : s.rip = c.sha
  live : s.ms = none
  ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

variable {w : Region} {sp : Val} {site : HashSite}

theorem Window.hashAlignment (win : Window c sp w) (fast : c.image.accelerated = true) :
    c.sha.toNat % 16 = 0 := by
  have delta : (BitVec.ofInt 64 c.image.artifact.shaDelta).toNat % 16 = 0 := by
    generalize c.image = i at fast ⊢
    cases i <;> first | contradiction | decide +kernel
  simp only [Context.sha, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  rw [Nat.add_mod, win.base, delta]

theorem Prepared.size (p : Prepared c sp w s site a) : (packet a).size < 2^64 := by
  change 24 + a.size < 2^64
  have := p.fit.bounded
  omega

theorem Prepared.space (p : Prepared c sp w s site a) (win : Window c sp w) :
    (s.regs.get .rsp).toNat % 16 = 8 ∧ 504 ≤ (s.regs.get .rsp).toNat := by
  rw [p.stack, BitVec.toNat_sub]
  change ((2^64 - 8 + sp.toNat) % 2^64) % 16 = 8 ∧ 504 ≤ (2^64 - 8 + sp.toNat) % 2^64
  have := win.stack
  have := win.available
  have := sp.isLt
  omega

theorem Prepared.src (p : Prepared c sp w s site a) :
    Crypto.X86_64.inputRegion s (packet a).size = regionSlice w 344 (packet a).size :=
  congrArg (fun x => (⟨x,(packet a).size⟩ : Region)) p.input

theorem Prepared.dst (p : Prepared c sp w s site a) :
    Crypto.X86_64.outputRegion s = regionSlice w site.outOff 32 :=
  congrArg (fun x => (⟨x,32⟩ : Region)) p.output

theorem Prepared.frame (p : Prepared c sp w s site a) :
    Crypto.X86_64.stackRegion s = stackRegion sp 512 := by
  unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase stackRegion
  rw [p.stack, BitVec.sub_sub]
  rfl

theorem Prepared.outBound (p : Prepared c sp w s site a) : site.outOff + 32 ≤ w.bytes :=
  Nat.le_trans (out_position site).2 (Nat.le_trans (Nat.le_add_right _ _) p.fit.extent)

theorem Prepared.held (p : Prepared c sp w s site a) (win : Window c sp w)
    (q : Val) (hit : (Crypto.X86_64.outputRegion s).Contains q ∨
      (Crypto.X86_64.stackRegion s).Contains q) : c.sc.exclusive q := by
  rw [p.dst, p.frame] at hit
  exact hit.elim (fun h => win.workHeld _ (regionSlice_inside _ _ _ win.valid p.outBound _ h))
    (win.stackHeld _)

#print axioms out_position
#print axioms Window.hashAlignment
#print axioms Prepared.size
#print axioms Prepared.space
#print axioms Prepared.src
#print axioms Prepared.dst
#print axioms Prepared.frame
#print axioms Prepared.outBound
#print axioms Prepared.held

end Crypto.BlsXmd.X86_64
