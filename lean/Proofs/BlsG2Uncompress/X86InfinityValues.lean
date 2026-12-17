import Proofs.BlsG2Uncompress.X86ProfileInfinityReturn
import Proofs.BlsG2Uncompress.PointMemory

set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView DataByte)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice slice_valid slice_inside)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (writeWords)
open EthLib.Base.ByteOrder (toLE)

def oneAddress (base : Val) := base + BitVec.ofNat 64 x86OneDelta

structure StoreArea (base : Val) (r : Authority) (s : Cpu) : Prop where
  src : (Region.mk (oneAddress base) 48).Valid
  dest : (pointRegion (s.regs.get .rbp)).Valid
  sep : (Region.mk (oneAddress base) 48).Disjoint (pointRegion (s.regs.get .rbp))
  literal : (readWords (byteView s.mem) (oneAddress base)).bytes = toLE 48 (2 ^ 384 % BlsFpNeg.modulus)
  read : ∀ i < 6, ∀ p, DataByte ⟨false, oneAddress base + BitVec.ofNat 64 (8 * i), 8⟩ p →
    X86.canonical p = true ∧ r.readable p
  write : ∀ i < 36, ∀ p, DataByte ⟨true, s.regs.get .rbp + BitVec.ofNat 64 (8 * i), 8⟩ p →
    X86.canonical p = true ∧ r.writable p

variable {base : Val} {r : Authority} {s : Cpu}

theorem StoreArea.writable (area : StoreArea base r s) (start n : Nat) (fits : start + n ≤ 36)
    {dst : Val} (eq : dst = s.regs.get .rbp + BitVec.ofNat 64 (8 * start)) :
    ∀ i < n, ∀ p, DataByte ⟨true, dst + BitVec.ofNat 64 (8 * i), 8⟩ p →
      X86.canonical p = true ∧ r.writable p := by
  intro i hi p hit
  apply area.write (start + i) (by omega) p
  rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add] at hit
  exact hit

theorem StoreArea.field (area : StoreArea base r s) (off : Nat) (fits : off + 48 ≤ 288)
    {dst : Val} (eq : dst = s.regs.get .rbp + BitVec.ofNat 64 off) :
    (copiedRegion dst 6).Valid ∧ (copiedRegion dst 6).Disjoint (copiedRegion (oneAddress base) 6) := by
  rw [eq]
  refine ⟨slice_valid _ off 48 area.dest fits (by decide), ?_⟩
  intro p h
  exact area.sep p ⟨h.2, slice_inside _ off 48 area.dest fits (by decide) p h.1⟩

theorem assembled (s a b c d : Cpu) (src : Val)
    (ea : byteView a.mem = copyWords (byteView s.mem) (s.regs.get .rbp) src 6)
    (eb : byteView b.mem = writeWords (byteView a.mem) (a.regs.get .rbp + 48#64) (fun _ => 0#64) 6)
    (ec : byteView c.mem = copyWords (byteView b.mem) (b.regs.get .rbp + 96#64) src 6)
    (ed : byteView d.mem = writeWords (byteView c.mem) (c.regs.get .rbp + 144#64) (fun _ => 0#64) 18)
    (x : a.regs.get .rbp = s.regs.get .rbp) (xh : b.regs.get .rbp = s.regs.get .rbp)
    (y : c.regs.get .rbp = s.regs.get .rbp) :
    byteView d.mem = infinityStores (byteView s.mem) (s.regs.get .rbp) src := by
  rw [ed, ec, eb, ea, x, xh, y]
  rfl

structure Stored (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + 0x1b1#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : byteView t.mem = infinityStores (byteView s.mem) (s.regs.get .rbp) (oneAddress base)
  point : readPoint (byteView t.mem) (s.regs.get .rbp) = infinityPoint

theorem store_effect (area : StoreArea base r s) (pc : s.rip = base + 0x88#64) (live : s.ms = none) :
    StorePermissions r s ∧ Stored base s (infinityStored s) := by
  have a := one_replay_frame .infinityX base s live pc
  have b := zero_replay_frame .infinityX (xLow s) a.2.2.1
  have bl := zero_replay_live .infinityX (xLow s) a.2.2.1
  have pos : (xWritten s).rip = base + 0xf1#64 := by
    have ax : (xLow s).rip = base + 0xc1#64 := by
      exact a.2.2.2.trans ((congrArg (· + 57#64) pc).trans (by rw [BitVec.add_assoc]; rfl))
    exact (zero_replay_pc .infinityX (xLow s) a.2.2.1).trans
      ((congrArg (· + 48#64) ax).trans (by rw [BitVec.add_assoc]; rfl))
  have c := one_replay_frame .infinityY base (xWritten s) bl pos
  have d := zero_replay_frame .infinityYZ (yLow s) c.2.2.1
  have x : (xLow s).regs.get .rbp = s.regs.get .rbp := a.2.1
  have xh : (xWritten s).regs.get .rbp = s.regs.get .rbp := b.2.trans x
  have y : (yLow s).regs.get .rbp = s.regs.get .rbp := c.2.1.trans xh
  have start : s.regs.get .rbp = s.regs.get .rbp + BitVec.ofNat 64 0 := by simp
  have high : (xWritten s).regs.get .rbp + 96#64 = s.regs.get .rbp + 96#64 := by rw [xh]
  obtain ⟨xv, xs⟩ := area.field 0 (by decide) start
  obtain ⟨yv, ys⟩ := area.field 96 (by decide) high
  have mem := assembled s (xLow s) (xWritten s) (yLow s) (infinityStored s) (oneAddress base)
    (store_one .infinityX base s live pc area.src xv xs) (zero_output .infinityX (xLow s) a.2.2.1)
    (store_one .infinityY base (xWritten s) bl pos area.src yv ys) (zero_output .infinityYZ (yLow s) c.2.2.1)
    x xh y
  refine ⟨⟨one_grants .infinityX base r s live pc area.read (area.writable 0 6 (by decide) start),
    zero_grants .infinityX r (xLow s) a.2.2.1 (area.writable 6 6 (by decide) (congrArg (· + 48#64) x)),
    one_grants .infinityY base r (xWritten s) bl pos area.read (area.writable 12 6 (by decide) high),
    zero_grants .infinityYZ r (yLow s) c.2.2.1 (area.writable 18 18 (by decide) (congrArg (· + 144#64) y))⟩,
    ⟨?_, zero_replay_live .infinityYZ (yLow s) c.2.2.1, d.1.trans (c.1.trans (b.1.trans a.1)), mem, ?_⟩⟩
  · have cy : (yLow s).rip = base + 0x12a#64 :=
      c.2.2.2.trans ((congrArg (· + 57#64) pos).trans (by rw [BitVec.add_assoc]; rfl))
    exact (zero_replay_pc .infinityYZ (yLow s) c.2.2.1).trans
      ((congrArg (· + 135#64) cy).trans (by rw [BitVec.add_assoc]; rfl))
  · rw [mem, infinity_value _ _ _ area.dest area.src area.sep area.literal]

#print axioms StoreArea.writable
#print axioms StoreArea.field
#print axioms assembled
#print axioms store_effect

end Crypto.BlsG2Uncompress.X86_64
