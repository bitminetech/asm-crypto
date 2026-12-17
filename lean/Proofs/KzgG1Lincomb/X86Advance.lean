import Proofs.X86_64.Memory64
import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.X86Copy

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}


structure Quiet (w : Session) (b : Bool) (s t : Cpu) (off : Nat) : Prop extends w.Here b t off where
  outside : Outside w.frame.area (view s) (view t)

theorem Quiet.preserves (h : w.Quiet b s t off) {n : Nat}
    (g : Converted w.req w.vector (view s) n) : Converted w.req w.vector (view t) n :=
  g.stack w.layout h.outside

theorem Quiet.stable (h : ∀ b, w.Quiet b (S b) (T b) off) : w.Stable S T :=
  fun _ hi b _ g => w.layout.keep_stack hi (h b).outside g

theorem Stable.trans (h : w.Stable S T) (g : w.Stable T U) : w.Stable S U :=
  fun _ hi b x v => g _ hi b x (h _ hi b x v)

theorem Here.pcEq (h : w.Here b s off) (g : w.Here b' t off) : s.rip = t.rip := h.pc.trans g.pc.symm
theorem Core.spEq (h : w.Core b s) (g : w.Core b' t) : s.regs.get .rsp = t.regs.get .rsp := h.stack.trans g.stack.symm

open Crypto.X86_64 (byteView_read64 byteView_write64 read64_write64)

theorem Core.grants (h : w.Core b s) (z : w.Shared) (hi : i+8 ≤ 24) :
    MayRead (w.auth b) (s.regs.get .rsp + word i) ∧ MayWrite (w.auth b) (s.regs.get .rsp + word i) := by
  rw [h.stack]
  have valid := local_valid w.layout.good z.locals hi
  have sub := local_area w.layout.good z.locals hi
  constructor
  · rintro _ ⟨j,hj,rfl⟩
    exact h.active.ready.read _ (.inr (sub _ (caller_region_contains_offset _ valid j hj)))
  · rintro _ ⟨j,hj,rfl⟩
    exact h.active.ready.write _ (.inr (sub _ (caller_region_contains_offset _ valid j hj)))

structure Stored (w : Session) (s t : Cpu) (i : Nat) (v : Val) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  mem : t.mem = s.mem.writeSize .q (s.regs.get .rsp + word i) v

variable {v : Val}

theorem Stored.slot (h : w.Stored s t i v) (z : w.Shared) (a : w.Core b s) (hi : i+8 ≤ 24) :
    Outside (localSlot w.frame i) (view s) (view t) := by
  rw [view,view,h.mem,byteView_write64,a.stack]
  exact fun p hp => Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
    (Crypto.ARM64.Imported.caller_outside_delta _ (local_valid w.layout.good z.locals hi) p hp)

theorem Stored.protected (h : w.Stored s t i v) (z : w.Shared) (a : w.Core b s) (hi : i+8 ≤ 24) :
    Protected w.req w.frame (view s) (view t) := by
  have outside := h.slot z a hi
  exact .stack (fun p hp => outside p (mt (local_area w.layout.good z.locals hi p) hp))
    (fun p => rfl) (fun p hp => outside p (fun hit =>
      w.layout.good.workspace_saved p ⟨local_inside w.layout.good z.locals hi p hit,hp⟩))

theorem Stored.value (h : w.Stored s t i v) :
    t.mem.readSize .q (t.regs.get .rsp + word i) = v := by rw [h.stack,h.mem,read64_write64]

theorem Stored.kept (h : w.Stored s t 16 v) (z : w.Shared) (a : w.Core b s) :
    window t = window s := by
  have out := h.slot z a (by decide)
  have split := local_split w.layout.good z.locals (i := 8) (j := 16) (by decide) (by decide)
  have same := local_same (t := view t) (m := view s) w.layout.good z.locals (i := 8) (by decide)
    (fun p hp => out p (fun hit => split p ⟨hp,hit⟩))
  rw [window,window,h.stack,a.stack]
  simpa only [view,byteView_read64] using same

theorem ready_digit (h : w.Core b s) (hi : i < w.req.n) (hk : k < 32) :
    canonical ((w.req.converted i).base + word k) = true ∧ (w.auth b).readable ((w.req.converted i).base + word k) :=
  h.active.ready.read _ ((w.layout.converted hi).readable _
    (caller_region_contains_offset _ (w.layout.converted hi).valid k hk))

theorem cursor_inc (h : i < 2^64) : word i + 1#64 = word (i+1) := by rw [word,word,BitVec.ofNat_add]
theorem cursor_dec (h : 0 < i) : word i + (-1#64) = word (i-1) := by
  rw [← BitVec.sub_eq_add_neg]
  have e : word (i-1) + 1#64 = word i := by
    rw [word,word,← show BitVec.ofNat 64 1 = 1#64 from rfl,← BitVec.ofNat_add,Nat.sub_add_cancel h]
  rw [← e,BitVec.add_sub_cancel]

theorem word_lt (hi : i < 2^64) (hl : l < 2^64) : word i < word l ↔ i < l := by
  simp only [word,BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hl]
theorem word_zero (hi : i < 2^64) : word i = 0#64 ↔ i = 0 := by
  rw [← BitVec.toNat_inj];rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi];rfl

theorem cursor_shift (j : Nat) : word j <<< 5 = word (32*j) := by
  rw [← BitVec.toNat_inj,BitVec.toNat_shiftLeft,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,Nat.mul_comm 32,Nat.mod_mul_mod]

theorem cursor_mul (j : Nat) : word j * 144#64 = word (144*j) := by
  rw [word,word,BitVec.ofNat_mul,BitVec.mul_comm]

theorem SessionLimit (w : Session) : w.req.n < 2^64 := by have := w.layout.valid.fit;omega
end Session
end Crypto.Kzg.G1Lincomb.X86_64
