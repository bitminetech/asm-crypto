import Proofs.BlsKeyCacheFill.X86Admission
import Proofs.BlsG1Uncompress.ARMBytes

set_option maxRecDepth 22000
set_option maxHeartbeats 5200000

namespace Crypto.BlsKeyCacheFill.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event DataByte counter_frame)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsKeyValidatePoint.X86_64 (byteView_cells)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsG1Double (pointValue coordinates)
open EthLib.Cryptography.Bls (G1 Fp)

structure Public (a b : Cpu) : Prop where
  stack : a.regs.get .rsp = b.regs.get .rsp
  layout : request a = request b
  inputs : SameInputs (request a) (byteView a.mem) (byteView b.mem)
  link : a.mem.readSize .q (a.regs.get .rsp) = b.mem.readSize .q (b.regs.get .rsp)

structure Session (adx : Bool) (base : Val) where
  cpu : Cpu
  actual : Authority
  res : Resources adx base cpu actual

variable {adx : Bool} {base : Val} {s : Session adx base} {t u : Cpu}

def Session.rights (a : Session adx base) := authority adx base a.cpu a.actual
abbrev Session.path (a : Session adx base) := LinkedReplay (family adx base) a.rights

structure Active (s : Session adx base) (t : Cpu) : Prop where
  path : ∃ e, s.path s.cpu e t
  stack : t.regs.get .rsp = s.cpu.regs.get .rsp - 200#64
  live : t.ms = none

theorem Session.frozen {e} (run : s.path s.cpu e t) (p : Val)
    (hit : (scopeAt adx base s.cpu).shared p) : t.mem.read p = s.cpu.mem.read p :=
  run.keeps_unwritable p (fun h => s.res.separated p h.2 hit)

theorem Active.code (a : Active s t) : loaded instructions base t := by
  obtain ⟨e,path⟩ := a.path
  intro j hj
  have h := caller_region_contains_offset _ s.res.imageValid j hj
  change UInt8.ofBitVec (t.mem.read (base + BitVec.ofNat 64 j)) = _
  rw [Session.frozen (s := s) path (base + BitVec.ofNat 64 j) (.inl (.inl h))]
  exact s.res.ownCode j hj

theorem Session.write (s : Session adx base) (p : Val) (h : (scopeAt adx base s.cpu).exclusive p) :
    canonical p = true ∧ s.rights.writable p :=
  ⟨s.res.canonical p (.inr h),s.res.write p h,h⟩

theorem Session.read (s : Session adx base) (p : Val) (h : readAt adx base s.cpu p) :
    canonical p = true ∧ s.rights.readable p :=
  ⟨s.res.canonical p h.protected,s.res.read p h,h.protected⟩

theorem Active.push_inside (a : Active s t) (p : Val)
    (h : DataByte ⟨true,t.regs.get .rsp-8#64,8⟩ p) : (layoutAt s.cpu).callee.Contains p := by
  obtain ⟨j,bound,rfl⟩ := h
  have pos : t.regs.get .rsp - 8#64 + BitVec.ofNat 64 j =
      ((layoutAt s.cpu).callee).base + BitVec.ofNat 64 (2504+j) := by
    change _ = (s.cpu.regs.get .rsp - 2712#64 + 0#64) + _
    rw [a.stack,BitVec.ofNat_add]
    bv_omega
  rw [pos]
  exact caller_region_contains_offset _ ((stack_good s.cpu s.res.room).extent 0 2512
    (by change 0 + 2512 ≤ 2712;decide)) _ (by change j < 8 at bound;change _ < 2512;omega)

theorem Active.push_write (a : Active s t) (p : Val)
    (h : DataByte ⟨true,t.regs.get .rsp-8#64,8⟩ p) : canonical p = true ∧ s.rights.writable p :=
  s.write p (.inl ((stack_good s.cpu s.res.room).inside 0 2512 (by change 0+2512 ≤ 2712;decide) p (a.push_inside p h)))

theorem Active.pushed (a : Active s t) (link : Val)
    (mem : u.mem = t.mem.writeSize .q (t.regs.get .rsp-8#64) link) (x : Val)
    (off : ¬(layoutAt s.cpu).callee.Contains x) :
    (byteView u.mem).cells x = (byteView t.mem).cells x := by
  rw [mem]
  apply byteView_cells
  apply counter_frame
  by_contra h
  apply off
  apply a.push_inside
  exact ⟨(x-(t.regs.get .rsp-8#64)).toNat, by change _ < 8;omega,
    by simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq];rw [BitVec.add_comm,BitVec.sub_add_cancel]⟩

end Crypto.BlsKeyCacheFill.X86_64
