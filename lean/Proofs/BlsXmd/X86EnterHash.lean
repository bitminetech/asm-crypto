import Proofs.BlsXmd.X86Header
import Proofs.BlsXmd.X86Invoke
import Proofs.BlsXmd.ARMRange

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


variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_aligned)
open Crypto.X86_64 (byteView_read byteView_read64)

variable {w : Region} {sp : Val} {site : HashSite}

open Crypto.BlsXmd.ARM64 (Holds Writes)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.Kzg.Challenge.X86_64 (move_q lea_q store_imm_q store_reg_q move_imm_d)
open Crypto.X86_64 (dataAccesses operandAccess byteView_write64 byteView_write)
open Crypto.BlsXmd.ARM64 (headerMem encoded_packet header_frame)

open Crypto.BlsXmd.ARM64 (Same part_mem part_byte)

def HashSite.entry (site : HashSite) (c : Context) (s : Cpu) := jump c.sha (site.args s)
def HashSite.link (site : HashSite) (base : Val) := addr base (site.offset+5)

theorem Packet.callPC (p : Packet c sp w s site a) : (site.args s).rip = addr c.base site.offset := by
  change s.rip + 30#64 = _
  rw [p.pc,addr,BitVec.add_assoc]
  cases site <;> rfl

theorem HashSite.keep (site : HashSite) (s : Cpu) (r : GPR)
    (ax : r ≠ .rax) (di : r ≠ .rdi) (si : r ≠ .rsi) : (site.args s).regs.get r = s.regs.get r := by
  simp only [args,header,Regs.get_set_ne _ _ _ _ si.symm,Regs.get_set_ne _ _ _ _ di.symm,
    Regs.get_set_ne _ _ _ _ ax.symm]

theorem Packet.stackArg (p : Packet c sp w s site a) : (site.args s).regs.get .rsp = sp :=
  (site.keep _ _ (by decide) (by decide) (by decide)).trans p.stack

theorem Packet.link (p : Packet c sp w s site a) :
    (site.entry c s).mem.readSize .q ((site.entry c s).regs.get .rsp) = site.link c.base := by
  rw [HashSite.entry,return_slot,p.callPC,HashSite.link,addr,BitVec.add_assoc,← BitVec.ofNat_add]
  rfl

theorem Packet.source (p : Packet c sp w s site a) :
    (site.entry c s).regs.get .rdi = addr w.base 344 := by
  rw [HashSite.entry,(call_registers _ _).2.1 _ (by decide)]
  simpa (config := {decide := true}) [HashSite.args,header,Regs.get_set_ne] using p.pointer

theorem Packet.dest (p : Packet c sp w s site a) :
    (site.entry c s).regs.get .rsi = addr w.base site.outOff := by
  rw [HashSite.entry,(call_registers _ _).2.1 _ (by decide)]
  simp only [HashSite.args,Regs.get_set_same,p.work,addr,BitVec.add_assoc]
  cases site <;> rfl

theorem Packet.stackIn (p : Packet c sp w s site a) :
    (site.entry c s).regs.get .rsp = sp - 8#64 := by
  rw [HashSite.entry,(call_registers _ _).1,p.stackArg]

theorem Packet.header (p : Packet c sp w s site a) :
    Writes (byteView s.mem) (byteView (site.args s).mem) (addr w.base 344) 24 := by
  change Writes _ (byteView (Crypto.BlsXmd.X86_64.header s).mem) _ _
  rw [header_memory,p.pointer]
  exact header_frame _ _ _

theorem Packet.pushed (p : Packet c sp w s site a) :
    Writes (byteView (site.args s).mem) (byteView (site.entry c s).mem)
      (addr (stackRegion sp 512).base 504) 8 := by
  have slot : sp - 8#64 = addr (stackRegion sp 512).base 504 := by
    change sp - 8#64 = sp - 512#64 + 504#64
    bv_omega
  rw [HashSite.entry,(call_registers _ _).2.2.1,byteView_write64,p.stackArg,slot]
  exact Writes.word _ _ _

theorem worker_length (i : Image) : byteLength (chunks (.worker i)) = 612 := by
  rw [(chunks_match _).2]
  cases i <;> decide +kernel

theorem Packet.prepared (p : Packet c sp w s site a) (win : Window c sp w)
    (ready : Loaded c s) : Prepared c sp w (site.entry c s) site a := by
  refine ⟨p.fit,p.stackIn,p.source,p.dest,?_,rfl,p.live,?_⟩
  · rw [p.source]
    have old : EncodedByteList (byteView (site.args s).mem) (addr w.base 344) (Crypto.BlsXmd.packet a) := by
      change EncodedByteList (byteView (Crypto.BlsXmd.X86_64.header s).mem) _ _
      rw [header_memory,p.pointer,p.count]
      apply encoded_packet _ _ _ p.fit.bounded
      rw [addr_add];exact p.data
    have keep := p.pushed.apart (stackRegion_valid _ _ win.available)
      (by change 504+8 ≤ 512;decide) win.workStack
    exact old.preserved p.fit.layout (Nat.le_refl _) (regionSlice_valid _ _ _ win.valid p.fit.extent)
      (fun q hit => keep _ (regionSlice_inside _ _ _ win.valid p.fit.extent q hit))
  · rw [p.link]
    exact (ready.worker.text.code (site.offset+5) (by
      change _ < byteLength (chunks (.worker c.image))
      rw [worker_length]; cases site <;> decide)).1

def HashSite.edgeLog (site : HashSite) (c : Context) (sp : Val) : List Event :=
  [(addr c.base site.offset,⟨.call (.rel (site.disp c.image)),5⟩,[wr (sp - 8#64)])]

theorem Packet.enter (p : Packet c sp w s site a) (win : Window c sp w)
    (ready : Loaded c s) :
    Path c s (site.headerLog c.base w.base ++ site.edgeLog c sp) (site.entry c s) := by
  have first := p.run win ready
  have next := win.call (ready.keep first) p.callPC p.live p.stackArg
  rw [edge,p.callPC,p.stackArg] at next
  exact .append first next

#print axioms Packet.callPC
#print axioms HashSite.keep
#print axioms Packet.stackArg
#print axioms Packet.link
#print axioms Packet.source
#print axioms Packet.dest
#print axioms Packet.stackIn
#print axioms Packet.header
#print axioms Packet.pushed
#print axioms worker_length
#print axioms Packet.prepared
#print axioms Packet.enter

end Crypto.BlsXmd.X86_64
