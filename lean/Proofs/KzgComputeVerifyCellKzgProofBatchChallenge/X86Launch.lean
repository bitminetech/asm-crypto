import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ChildStack
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Region Address)
open Crypto.X86_64 (byteView_write64)
open Crypto.BlsG1Mul.Standard.X86_64 (called)

variable {s u v : Cpu} {b : Buffers} {q : Request} {fixed : Region → Prop}
  {base : Address} {c : CallSite}

structure Launch (s v u : Cpu) (c : CallSite) (base : Address) : Prop where
  atSite : AtCall base c v
  frame : ChildStack s u
  pc : u.rip = c.target base
  link : u.mem.readSize .q (u.regs.get .rsp) = c.link base
  first : u.regs.get .rdi = v.regs.get .rdi
  second : u.regs.get .rsi = v.regs.get .rsi
  third : u.regs.get .rdx = v.regs.get .rdx
  sp : u.regs.get .rsp + 8#64 = v.regs.get .rsp
  memory : byteView u.mem = (byteView v.mem).write64 (u.regs.get .rsp) (c.link base)
  live : u.ms = v.ms
  localEq : locals v = locals (saved s)
  saved0 : u.regs.get .rbx = v.regs.get .rbx
  saved1 : u.regs.get .rbp = v.regs.get .rbp
  saved2 : u.regs.get .r12 = v.regs.get .r12
  saved3 : u.regs.get .r13 = v.regs.get .r13
  saved4 : u.regs.get .r14 = v.regs.get .r14
  saved5 : u.regs.get .r15 = v.regs.get .r15

theorem AtCall.launch (pos : AtCall base c v) (a : EntryData s b q fixed)
    (frame : v.regs.get .rsp = s.regs.get .rsp - 72#64) :
    Launch s v (c.child base v) c base := by
  let u := c.child base v
  have sp : u.regs.get .rsp = v.regs.get .rsp - 8#64 := Regs.get_set_same v.regs .rsp (v.regs.get .rsp - 8#64)
  have level : u.regs.get .rsp = s.regs.get .rsp - 80#64 := by rw [sp,frame];bv_omega
  have memory : byteView u.mem = (byteView v.mem).write64 (u.regs.get .rsp) (c.link base) := by
    rw [sp]
    exact byteView_write64 _ _ _
  have link : u.mem.readSize .q (u.regs.get .rsp) = c.link base := by
    rw [byteView_read64,memory,stored]
  have kept (r : GPR) (ne : GPR.rsp ≠ r) : u.regs.get r = v.regs.get r :=
    Regs.get_set_ne _ _ _ _ ne
  have eq : locals v = locals (saved s) := by rw [locals,locals,saved,framed_stack,frame]
  refine ⟨pos,a.child_stack level,rfl,link,kept _ (by decide),kept _ (by decide),kept _ (by decide),
    ?_,memory,rfl,eq,kept _ (by decide),kept _ (by decide),kept _ (by decide),
    kept _ (by decide),kept _ (by decide),kept _ (by decide)⟩
  change u.regs.get .rsp + 8#64 = _
  rw [sp,BitVec.sub_add_cancel]

namespace Launch
variable (h : Launch s v u c base)
include h

theorem away {r : Region} (sep : (linkSlot u).Disjoint r) :
    Same (byteView v.mem) (byteView u.mem) r := by
  rw [h.memory]
  exact write_away _ _ _ h.frame.link sep

theorem localData : Same (byteView v.mem) (byteView u.mem) (locals v) := by
  rw [h.localEq]
  exact h.away h.frame.localLink


theorem stable (a : EntryData s b q fixed) (ready : b.Ready q) :
    b.Stable q (byteView v.mem) (byteView u.mem) := by
  have keep (r : Region) (sub : ∀ p, r.Contains p → b.scratch.Contains p) :
      Same (byteView v.mem) (byteView u.mem) r :=
    h.away (fun p hit => a.regions.stackStorage p ⟨h.frame.held p hit.1,sub p hit.2⟩)
  exact ⟨fun r hr => h.away (fun p hit => a.regions.stackInput _ hr p ⟨h.frame.held p hit.1,hit.2⟩),
    keep _ (ready.inside _ (by simp)).2,keep _ (ready.inside _ (by simp)).2,
    h.away (fun p hit => a.regions.stackOutput p ⟨h.frame.held p hit.1,hit.2⟩)⟩

#print axioms stable
end Launch
#print axioms AtCall.launch
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
