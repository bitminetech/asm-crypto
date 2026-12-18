import Proofs.BlsXmd.X86Window
import Proofs.BlsXmd.X86Fragments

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

section
variable {base target disp : Val} {r : Region} {n : Nat}

def jump (target : Val) (s : Cpu) := (s.push .q (s.rip + 5#64)).setRip target
def edge (s : Cpu) (disp : Val) : List Event :=
  [(s.rip,⟨.call (.rel disp),5⟩,[⟨true,s.regs.get .rsp - 8#64,8⟩])]

theorem call_registers (target : Val) (s : Cpu) :
    (jump target s).regs.get .rsp = s.regs.get .rsp - 8#64 ∧
      (∀ r, r ≠ .rsp → (jump target s).regs.get r = s.regs.get r) ∧
      (jump target s).mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64) ∧
      (jump target s).rip = target ∧ (jump target s).ms = s.ms := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · simp only [jump, Cpu.push, Cpu.setRip, Size.bytes, Cpu.setReg, Cpu.writeMem,
      Value.writeView_q, Regs.get_set_same]
    rfl
  · intro r diff
    simp only [jump, Cpu.push, Cpu.setRip, Size.bytes, Cpu.setReg, Cpu.writeMem, Value.writeView_q]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm diff)

theorem return_slot (target : Val) (s : Cpu) :
    (jump target s).mem.readSize .q ((jump target s).regs.get .rsp) = s.rip + 5#64 := by
  rw [(call_registers target s).1, (call_registers target s).2.2.1]
  exact Crypto.X86_64.read64_write64 _ _ _


theorem Context.write (held : ∀ p, r.Contains p → c.sc.exclusive p)
    (valid : r.Valid) (fits : off + n ≤ r.bytes) :
    Granted c.auth ⟨true,addr r.base off,n⟩ := by
  rintro _ ⟨i,hi,rfl⟩
  change i < n at hi
  rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h := held _ (caller_region_contains_offset r valid (off + i) (by omega))
  exact ⟨c.canonicalData _ (.inr h),c.writable _ h⟩

theorem Context.read (held : ∀ p, r.Contains p → c.sc.protected p)
    (valid : r.Valid) (fits : off + n ≤ r.bytes) :
    Granted c.auth ⟨false,addr r.base off,n⟩ := by
  rintro _ ⟨i,hi,rfl⟩
  change i < n at hi
  rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h := held _ (caller_region_contains_offset r valid (off + i) (by omega))
  exact ⟨c.canonicalData _ h,c.readable _ h⟩

theorem Placed.jump (h : Placed c j s)
    (parsed : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (part c j)) off =
      some ⟨.call (.rel disp),5⟩) (small : off < 2^64)
    (pc : s.rip = start c j + BitVec.ofNat 64 off) (live : s.ms = none)
    (whereTo : s.rip + 5#64 + disp = target)
    (can : canonical target = true) (slot : Granted c.auth ⟨true,s.regs.get .rsp - 8#64,8⟩) :
    Path c s (edge s disp) (jump target s) := by
  have granted : PermittedAccesses c.auth s ⟨.call (.rel disp),5⟩ [⟨true,s.regs.get .rsp-8#64,8⟩] :=
    ⟨fetch_grant h.text parsed pc,fun d seen => (List.mem_singleton.mp seen).symm ▸ slot⟩
  have path := fetched_step parsed pc small h.code live (.direct disp) rfl granted
  rw [Crypto.HMACSHA256.X86_64.direct_call _ _ live (whereTo ▸ can),whereTo] at path
  exact .scalar h path

end

def HashSite.offset : HashSite → Nat
  | .dst => 123
  | .seed => 313
  | .block => 471

def HashSite.disp (site : HashSite) (image : Image) :=
  BitVec.ofInt 64 (image.artifact.shaDelta - (site.offset+5 : Nat))

theorem HashSite.parsed (site : HashSite) (image : Image) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) site.offset =
      some ⟨.call (.rel (site.disp image)),5⟩ := by
  cases site
  · exact checked_shaCall_123 image
  · exact checked_shaCall_313 image
  · exact checked_shaCall_471 image

theorem HashSite.target (site : HashSite) (image : Image) :
    BitVec.ofNat 64 site.offset + (5#64 + site.disp image) = BitVec.ofInt 64 image.artifact.shaDelta := by
  cases site <;> cases image <;> decide +kernel

theorem Window.call (win : Window c sp w) (ready : Loaded c s)
    (pc : s.rip = addr c.base site.offset) (live : s.ms = none) (stack : s.regs.get .rsp = sp) :
    Path c s (edge s (site.disp c.image)) (jump c.sha s) := by
  apply ready.worker.jump (site.parsed c.image) (by cases site <;> decide) pc live
  · rw [pc,addr,BitVec.add_assoc,BitVec.add_assoc,site.target]; rfl
  · have sz : 0 < (hashBytes c.image).size := by unfold hashBytes; split <;> decide +kernel
    have h := c.canonicalData _ (c.grants.exec _ (ready.exec 0 sz))
    simpa only [BitVec.add_zero] using h
  · have slot : s.regs.get .rsp - 8#64 = addr (stackRegion sp 512).base 504 := by
      change s.regs.get .rsp - 8#64 = sp - 512#64 + 504#64
      rw [stack];bv_omega
    rw [slot]
    exact Context.write win.stackHeld (stackRegion_valid _ _ win.available) (by change _ ≤ 512;decide)

#print axioms call_registers
#print axioms return_slot
#print axioms Context.write
#print axioms Context.read
#print axioms Placed.jump
#print axioms HashSite.parsed
#print axioms HashSite.target
#print axioms Window.call

end Crypto.BlsXmd.X86_64
