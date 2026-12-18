import Proofs.BlsXmd.ARMBudget

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside regionSlice_valid
  regionSlices_disjoint EncodedByteList)

def HashSite.outOff : HashSite → Nat
  | .dst => 72
  | .seed => 8
  | .block => 40

theorem out_position (site : HashSite) :
    ((8 : Address) + site.result.zeroExtend 64) = BitVec.ofNat 64 site.outOff ∧
    site.outOff % 8 = 0 ∧ site.outOff + 32 ≤ 344 := by
  cases site <;> decide

structure Window (sc : BorrowScope) (fast : Bool) (base sp : Address) (work : Region) : Prop where
  aligned : work.base.toNat % 8 = 0
  valid : work.Valid
  available : 416 ≤ sp.toNat
  stack : sp.toNat % 16 = 0
  code : (hashText fast base).Valid
  workStack : work.Disjoint (stackRegion sp 416)
  workCode : work.Disjoint (hashText fast base)
  stackCode : (stackRegion sp 416).Disjoint (hashText fast base)
  textHeld : ∀ p, (hashText fast base).Contains p → sc.shared p
  workHeld : ∀ p, work.Contains p → sc.exclusive p
  stackHeld : ∀ p, (stackRegion sp 416).Contains p → sc.exclusive p

variable {sc : BorrowScope} {fast : Bool} {base sp : Address} {w : Region}
  {s : CPU} {a : ByteArray} {image : Image} {site : HashSite}

theorem addr_aligned (p : Address) (i : Nat) (base : p.toNat % 8 = 0) (off : i % 8 = 0) :
    (addr p i).toNat % 8 = 0 := by
  rw [addr,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Window.ready (win : Window sc fast base sp w) (fit : Fits w.bytes a)
    (site : HashSite) (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (hashCode fast base).CodeLoaded s.mem)
    (stack : s.sp = sp) (src : s.readReg64 .x0 = addr w.base 344)
    (dst : s.readReg64 .x1 = addr w.base site.outOff)
    (data : EncodedByteList s.mem (s.readReg64 .x0) (packet a))
    (read : ∀ p, sc.protected p → s.mem.canRead p 1 = true)
    (write : ∀ p, sc.exclusive p → s.mem.canWrite p 1 = true) :
    HashReady sc fast base s a := by
  have input : callerInput s (packet a).size = regionSlice w 344 (packet a).size := by
    unfold callerInput;rw [src];rfl
  have output : callerOutput s = regionSlice w site.outOff 32 := by
    unfold callerOutput;rw [dst];rfl
  have frame : callerStack s = stackRegion sp 416 := by
    unfold callerStack entryStack;rw [stack];rfl
  have size := fit.extent
  obtain ⟨_,align,bound⟩ := out_position site
  have space : site.outOff+32 ≤ w.bytes := by omega
  have inputIn := regionSlice_inside _ _ _ win.valid size
  have outputIn := regionSlice_inside _ _ _ win.valid space
  refine ⟨pc,live,loaded,fit.bounded,data,?_,?_,stack ▸ win.stack,stack ▸ win.available,
    ?_,?_,?_,win.code,?_,?_,?_,?_,?_,win.textHeld,?_,?_,?_,read,write⟩
  · rw [src];exact addr_aligned _ _ win.aligned (by decide)
  · rw [dst];exact addr_aligned _ _ win.aligned align
  · rw [input];exact regionSlice_valid _ _ _ win.valid size
  · rw [output];exact regionSlice_valid _ _ _ win.valid space
  · rw [frame];exact stackRegion_valid _ _ win.available
  · rw [input,output];exact regionSlices_disjoint _ _ _ _ _ win.valid bound size
  · rw [output,frame];exact fun p h => win.workStack p ⟨outputIn p h.1,h.2⟩
  · rw [output];exact fun p h => win.workCode p ⟨outputIn p h.1,h.2⟩
  · rw [frame,input];exact fun p h => win.workStack p ⟨inputIn p h.2,h.1⟩
  · rw [frame];exact win.stackCode
  · rw [input];exact fun p h => win.workHeld p (inputIn p h)
  · rw [output];exact fun p h => win.workHeld p (outputIn p h)
  · rw [frame];exact win.stackHeld

theorem site_pointers (image : Image) (base : Address) (site : HashSite)
    (work : s.readReg64 .x22 = w.base+8) :
    let e := site.entry image base s
    e.readReg64 .x0 = addr w.base 344 ∧ e.readReg64 .x1 = addr w.base site.outOff := by
  obtain ⟨_,src,dst,_⟩ := site_regs site image base s
  dsimp only
  rw [src,dst,work,BitVec.add_assoc,BitVec.add_assoc,(out_position site).1]
  exact ⟨rfl,rfl⟩

#print axioms out_position
#print axioms addr_aligned
#print axioms Window.ready
#print axioms site_pointers

end Crypto.BlsXmd.ARM64
