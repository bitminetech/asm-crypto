import Proofs.BlsFinalExponentiation.X86Exit

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.HMACSHA256.X86_64 (returnCode)

variable [FeatureProfile] {base : Val} {c d : Invocation base} {s t : Cpu}

structure SamePublic (c d : Invocation base) : Prop where
  size : c.size = d.size
  src : c.cpu.regs.get .rdi = d.cpu.regs.get .rdi
  work : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi
  dst : c.cpu.regs.get .rdx = d.cpu.regs.get .rdx
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  link : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)

theorem SamePublic.layout (h : SamePublic c d) : c.layout = d.layout := by
  unfold Invocation.layout Buffers.layout buffers tableBase children
  rw [h.src,h.work,h.dst,h.stack,c.pc,d.pc,h.size]

theorem SamePublic.head (h : SamePublic c d) (ops : List Instr) (cases : ops = setupCode ∨ ops = smallCode) :
    headTrace ops c.cpu = headTrace ops d.cpu := by
  have pc : (guarded c.cpu).rip = (guarded d.cpu).rip := by rw [c.guard.pc,d.guard.pc,c.pc,d.pc,h.size]
  rw [headTrace,headTrace,guard_public c d h.stack h.work]
  rcases cases with rfl | rfl
  · rw [setup_trace _ c.guard.live,setup_trace _ d.guard.live,pc]
  · rw [small_trace _ c.guard.live,small_trace _ d.guard.live,pc]

def traceBound : Nat := guardCode.length + setupCode.length + bodyBound + (returnCode 8#64 4).length

theorem before_pair (c d : Invocation base) (h : SamePublic c d) :
    ∃ s t events, Before c s events ∧ Before d t events ∧
      events.length ≤ guardCode.length + setupCode.length + bodyBound := by
  by_cases fit : needed ≤ c.size
  · have fit' : needed ≤ d.size := h.size ▸ fit
    have left := setup_effect c fit
    have right := setup_effect d fit'
    have cur := right.cursor fit'
    have can := right.canonical
    rw [← h.stack,← h.layout] at cur
    rw [← h.layout] at can
    obtain ⟨u,v,events,bound,x,y⟩ := body_pair (left.cursor fit) cur (c.pc.trans d.pc.symm) left.canonical can
    rw [h.stack,h.layout] at y
    have other := body_exit d fit' y
    rw [← h.head setupCode (.inl rfl)] at other
    refine ⟨u,v,_,body_exit c fit x,other,?_⟩
    simp only [headTrace,List.length_append,observations_length]
    exact Nat.add_le_add (le_refl _) bound
  · have short := Nat.lt_of_not_ge fit
    have other := short_exit d (by rw [← h.size]; exact short)
    rw [← h.head smallCode (.inr rfl)] at other
    refine ⟨_,_,_,short_exit c short,other,?_⟩
    simp only [headTrace,List.length_append,observations_length]
    exact Nat.le_trans (Nat.add_le_add (le_refl _) (by decide : smallCode.length ≤ setupCode.length))
      (Nat.le_add_right _ _)

theorem paired (c d : Invocation base) (h : SamePublic c d) :
    ∃ u v events, Path c.cpu c.authority c.cpu events u ∧ Path d.cpu d.authority d.cpu events v ∧
      NativeResult c u ∧ NativeResult d v ∧ events.length ≤ traceBound := by
  obtain ⟨s,t,e,x,y,bound⟩ := before_pair c d h
  have eq := return_public (s := s) (t := t) (by rw [x.pc,y.pc,c.pc,d.pc])
    (by rw [x.ready.stack,y.ready.stack,h.stack]) x.ready.live y.ready.live
  obtain ⟨p,f⟩ := x.finish
  obtain ⟨q,g⟩ := y.finish
  rw [← eq] at q
  refine ⟨_,_,_,p,q,f,g,?_⟩
  rw [List.length_append,observations_length]
  exact Nat.add_le_add bound (le_refl _)

end Crypto.BlsFinalExponentiation.X86_64
