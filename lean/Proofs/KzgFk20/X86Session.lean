import Proofs.KzgFk20.X86Frame
import Proofs.KzgFk20.Pool
import Proofs.KzgFk20.X86Registers
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm)

abbrev view (s : Cpu) := (byteView s.mem)
abbrev States := Bool → Cpu
abbrev Events := List Crypto.X86_64.Event

structure Session where
  req : Request
  frame : Stack
  base : Address
  layout : Layout req frame
  pool : Pool req frame (base + word 5736)
  adx : Bool
  auth : Bool → Crypto.Baseline.Authority

namespace Session
variable (w : Session)

abbrev Parent (b : Bool) := Crypto.X86_64.Linked.LinkedReplay (mainFamily w.adx w.base) (w.auth b)

structure Ready (b : Bool) (s : Cpu) : Prop where
  code : Crypto.X86_64.FieldReplay.loaded (instructions w.adx) w.base s
  rights : Crypto.Poly1305.X86_64.CodeAuthority (instructions w.adx) w.base (w.auth b)
  read : ∀ p, available w.req w.frame p ∨ (Region.mk (w.base + word 5736) 48).Contains p → canonical p = true ∧ (w.auth b).readable p
  write : ∀ p, w.req.writable p ∨ w.frame.area.Contains p → canonical p = true ∧ (w.auth b).writable p


variable {w} {b b' : Bool} {es fs : Events} {e : Nat}
theorem Ready.path {off : Nat} {ops : List Instr} (h : w.Ready b s)
    (checked : checkFragment w.adx off ops = true)
    (site : s.rip = w.base + word off)
    (perm : Grants (w.auth b) ops s)
    (ok : (execute ops s).ms = none) :
    w.Parent b s (parentTrace ops s) (execute ops s) :=
  fragment_replay checked site h.code h.rights perm ok

theorem Ready.keep (h : w.Ready b s) (path : w.Parent b s es t) : w.Ready b t := by
  exact ⟨path.keeps_code ⟨h.rights.code,h.rights.separate⟩ h.code,h.rights,h.read,h.write⟩


abbrev source (w : Session) := w.base + word 5736

structure At (w : Session) (b : Bool) (s : Cpu) (off e : Nat) : Prop where
  ready : w.Ready b s
  mark : Iteration w.req w.frame w.base off e s

structure Filling (w : Session) (b : Bool) (s : Cpu) (e : Nat) : Prop where
  here : w.At b s (if e < 128 then 176 else 369) e
  one : One (view s) w.source

theorem At.pcEq (h : w.At b s off e) (g : w.At b' t off e) :
    s.rip = t.rip := h.mark.pc.trans g.mark.pc.symm

theorem At.spEq (h : w.At b s off e) (g : w.At b' t off e) :
    s.regs.get .rsp = t.regs.get .rsp := h.mark.stack.trans g.mark.stack.symm

theorem Filling.before (h : w.Filling b s e) (he : e < 128) : w.At b s 176 e := by
  simpa only [if_pos he] using h.here

def Filling.block (h : w.Filling b s e) (he : e < 128) : Pad :=
  w.pool.pad w.layout he h.one

theorem Filling.beginPad (h : w.Filling b s e) (he : e < 128) : PadEntry s (h.block he) :=
  (h.before he).mark.padEntry rfl rfl rfl

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.G1Fft (word_valid)

theorem Filling.permit (h : w.Filling b s e) (he : e < 128) : PermittedPad (w.auth b) (h.block he) := by
  constructor
  · intro j hj
    have valid := Crypto.HMACSHA256.regionSlice_valid _ (8*j) 8 w.pool.valid (by change 8*j+8 ≤ 48;omega)
    have inside := Crypto.HMACSHA256.regionSlice_inside _ (8*j) 8 w.pool.valid (by change 8*j+8 ≤ 48;omega)
    rintro _ ⟨i,hi,rfl⟩
    exact h.here.ready.read _ (.inr (inside _ (caller_region_contains_offset _ valid i hi)))
  · intro j hj
    obtain ⟨v,inside⟩ := word_valid (w.layout.valid.point he) rfl hj
    rintro _ ⟨i,hi,rfl⟩
    exact h.here.ready.write _ (.inl (w.layout.point_write he _ (inside _ (caller_region_contains_offset _ v i hi))))

theorem Ready.canonicalAt (a : w.Ready b s) (i : Nat)
    (bound : i < Crypto.Keccak256.byteLength (instructions w.adx)) : canonical (w.base + word i) = true :=
  (a.rights.code i bound).1

end Session

end Crypto.Kzg.Fk20.X86_64
