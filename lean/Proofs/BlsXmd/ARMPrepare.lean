import Proofs.BlsXmd.ARMWindow

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 660000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view)
open Crypto.HMACSHA256 (EncodedByteList)

structure Access (sc : BorrowScope) (m : Arm64.Memory) : Prop where
  read : ∀ p, sc.protected p → m.canRead p 1 = true
  write : ∀ p, sc.exclusive p → m.canWrite p 1 = true

variable {sc : BorrowScope} {fast : Bool} {base sp : Address} {w : Region}
  {s : CPU} {a : ByteArray} {image : Image} {site : HashSite} {m t : Arm64.Memory}

theorem Access.keep {p : Address} {n : Nat} (h : Access sc m) (change : Writes m t p n) :
    Access sc t := by
  refine ⟨fun q g => change.read _ _ (h.read q g),?_⟩
  intro q g
  rw [change.write]
  exact h.write q g

theorem Access.store (h : Access sc m) (valid : w.Valid)
    (held : ∀ p, w.Contains p → sc.exclusive p) (off len : Nat) (fits : off+len ≤ w.bytes) :
    m.canWrite (addr w.base off) len = true := by
  apply caller_write_of_bytes
  intro i hi
  apply h.write
  apply held
  rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

theorem Access.load (h : Access sc m) (valid : w.Valid)
    (held : ∀ p, w.Contains p → sc.protected p) (off len : Nat) (fits : off+len ≤ w.bytes) :
    m.canRead (addr w.base off) len = true := by
  apply caller_read_of_bytes
  intro i hi
  apply h.read
  apply held
  rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

structure Prepared (sc : BorrowScope) (fast : Bool) (image : Image) (base : Address)
    (s : CPU) (site : HashSite) (w : Region) (a : ByteArray) : Prop where
  window : Window sc fast (shaBase image base) s.sp w
  fits : Fits w.bytes a
  access : Access sc s.mem
  pc : s.pc = addr base (site.atPC-28)
  live : s.status = .Running
  work : s.readReg64 .x22 = w.base+8
  count : site.count s = BitVec.ofNat 64 a.size
  payload : Holds s.mem (s.readReg64 .x22+360) a

theorem Prepared.header (h : Prepared sc fast image base s site w a) : HeaderRights s := by
  have size : 344 + (24+a.size) ≤ w.bytes := h.fits.extent
  have store := h.access.store h.window.valid h.window.workHeld
  constructor <;> rw [h.work,BitVec.add_assoc]
  · exact store 344 8 (by omega)
  · exact store 352 8 (by omega)
  · exact store 360 8 (by omega)

theorem entry_fields (site : HashSite) (image : Image) (base : Address) (s : CPU) :
    let e := site.entry image base s
    e.mem = (packetState site s).mem ∧ e.readReg64 .x0 = (packetState site s).readReg64 .x0 ∧
    e.pc = shaBase image base ∧ e.status = s.status := ⟨rfl,rfl,rfl,rfl⟩

theorem Prepared.entry (h : Prepared sc fast image base s site w a)
    (code : (hashCode fast (shaBase image base)).CodeLoaded s.mem)
    (loaded : (programAt (routine image) base).CodeLoaded s.mem) :
    HashReady sc fast (shaBase image base) (site.entry image base s) a := by
  obtain ⟨data,frame⟩ := hash_encoded h.fits.bounded h.count h.payload
  obtain ⟨mem,input,pc,live⟩ := entry_fields site image base s
  obtain ⟨src,dst⟩ := site_pointers image base site h.work
  have rights := h.access.keep frame
  have run := linked_hash_call (text := fun _ : Unit => programAt (routine image) base)
    (worker := ()) rfl h.pc loaded h.live h.header
  apply h.window.ready h.fits site pc (live.trans h.live) (run.keeps_code code)
    (site_regs site image base s).1 src dst
  · rw [mem,input];exact data
  · rw [mem];exact rights.read
  · rw [mem];exact rights.write

#print axioms Access.keep
#print axioms Access.store
#print axioms Access.load
#print axioms Prepared.header
#print axioms entry_fields
#print axioms Prepared.entry

end Crypto.BlsXmd.ARM64
