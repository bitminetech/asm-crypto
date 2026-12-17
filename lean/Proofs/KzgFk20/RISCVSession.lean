import Proofs.KzgFk20.RISCVFrame
import Proofs.KzgFk20.Pool
import Proofs.KzgFk20.RISCVRegisters
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm)
open Crypto.Baseline (Address)

abbrev view (s : CPU) := s.mem
abbrev States := Bool → CPU
abbrev Events := List (List Access)

structure Session where
  req : Request
  frame : Stack
  base : Address
  layout : Layout req frame
  pool : Pool req frame (base + word 4336)
namespace Session
variable (w : Session)

abbrev Parent (b : Bool) := Crypto.RISCV64.Linked.Replay (imagesAt w.base)

structure Ready (b : Bool) (s : CPU) : Prop where
  code : Crypto.RISCV64.Linked.Loaded (imagesAt w.base) s.mem
  exec : Crypto.Poly1305.RISCV64.CodeGrants Image.riscvInstructions w.base s
  read : ∀ p, available w.req w.frame p ∨ (Region.mk (w.base + word 4336) 48).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, w.req.writable p ∨ w.frame.area.Contains p → s.mem.canWrite p 1 = true


variable {w} {b b' : Bool} {es fs : Events} {e : Nat}
theorem Ready.path {off : Nat} {ops : List Crypto.X25519.Invert.RISCV64.Op} (h : w.Ready b s)
    (checked : Crypto.RISCV64.Linked.checkFragment referenceImages () off ops = true)
    (site : s.pc = w.base + word off)
    (perm : Crypto.X25519.Invert.RISCV64.DataGrants ops s) :
    w.Parent b s (observations ops s) (execute ops s) :=
  Crypto.RISCV64.Linked.fragment_replay (fragment w.base off ops checked) site h.code h.exec perm

theorem Ready.keep (h : w.Ready b s) (path : w.Parent b s es t) : w.Ready b t := by
  have perm := path.keeps_permissions
  refine ⟨path.keeps_code h.code,path.keeps_exec (r := ()) h.exec,?_,
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩
  intro p hp
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
    path.keeps_access (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.read p hp)



abbrev source (w : Session) := w.base + word 4336

structure At (w : Session) (b : Bool) (s : CPU) (off e : Nat) : Prop where
  ready : w.Ready b s
  mark : Iteration w.req w.frame w.base off e s

structure Filling (w : Session) (b : Bool) (s : CPU) (e : Nat) : Prop where
  here : w.At b s (if e < 128 then 158 else 266) e
  one : One (view s) w.source

theorem At.pcEq (h : w.At b s off e) (g : w.At b' t off e) :
    s.pc = t.pc := h.mark.pc.trans g.mark.pc.symm

theorem At.spEq (h : w.At b s off e) (g : w.At b' t off e) :
    s.reg 2#5 = t.reg 2#5 := h.mark.stack.trans g.mark.stack.symm

theorem Filling.before (h : w.Filling b s e) (he : e < 128) : w.At b s 158 e := by
  simpa only [if_pos he] using h.here

def Filling.block (h : w.Filling b s e) (he : e < 128) : Pad :=
  w.pool.pad w.layout he h.one

theorem Filling.beginPad (h : w.Filling b s e) (he : e < 128) : PadEntry s (h.block he) :=
  (h.before he).mark.padEntry rfl rfl rfl

theorem Filling.permit (h : w.Filling b s e) (he : e < 128) :
    PermittedPad (h.block he) := by
  have rights := w.pool.rights w.layout he h.one (fun q hq => h.here.ready.read q (.inr hq))
    (fun q hq => h.here.ready.write q (.inl hq))

  exact ⟨rights,fun j _ => G1Fft.word_aligned (a := ⟨w.source,48⟩) w.pool.aligned j,
    fun j _ => G1Fft.word_aligned (a := G1Fft.pointSlot w.req.points e) (w.layout.aligned.point e) j⟩

end Session

end Crypto.Kzg.Fk20.RISCV64
