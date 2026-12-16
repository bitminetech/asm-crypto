import Proofs.KzgInterpolate.RISCVThird
import Proofs.KzgInterpolate.Buffers
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Crypto.Kzg.Interpolate.RISCV64
open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access Width)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.Kzg.Domain.Qualified.Borrowing (read_byte_of_cell write_byte_of_cell)

structure Handoff (base : Addr) (s u : CPU) : Prop where
  pc : u.pc = fftBase base
  stack : u.reg 2#5 = s.reg 2#5 - 112#64
  dest : u.reg 10#5 = s.reg 10#5
  count : u.reg 11#5 = inputAddress base riscvReversalOrderDelta
  roots : u.reg 12#5 = s.reg 12#5
  flag : u.reg 13#5 = (inverseFlag base).base
  link : u.reg 1#5 = base + 94#64
  fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  write : ∀ p, (scope base s).protected p → s.mem.canWrite p 1 = true → u.mem.canWrite p 1 = true
  buffers : Buffers (poly s) (table s) s.mem u.mem

variable {base : Addr} {s start mid entry reversed : CPU} {c : Invocation base s} {env : Environment base s}
  {firstEvents rootEvents callEvents bitEvents : List (List Access)} {m mRoot mCall mBit : Machine}
  (first : FirstCall c env firstEvents m start) (root : RootsRun c env firstEvents m start rootEvents mRoot mid)
  (second : SecondCall (mid := mid) c env (firstEvents.length + rootEvents.length) mRoot callEvents mCall entry)
  (bit : ReversalRun first root second bitEvents mBit reversed)


  {out : CPU} {obs : List (List Access)} {final : Machine}
  (third : ThirdCall (mid := reversed) c env
    (firstEvents.length + rootEvents.length + callEvents.length + bitEvents.length) mBit obs final out)

include first root second bit third in
theorem ThirdCall.handoff : Handoff base s out := by
  obtain ⟨pc,sp⟩ := bit.arguments first root second
  obtain ⟨h9,h18⟩ := bit.buffers first root second
  obtain ⟨edge,link,mem⟩ := fft_entry_edge pc
  obtain ⟨stack,dest,n,a,f⟩ := fft_entry_arguments base reversed
  have reg (i : Crypto.RISCV64.Reg) : out.reg i = (fftEntry base reversed).reg i := by
    unfold CPU.reg
    rw [third.agree.registers]
  have cells (p : Addr) (held : (scope base s).protected p) : out.mem.cells p = reversed.mem.cells p := by
    have eq := third.agree.memory p held
    rw [mem] at eq
    exact eq.symm
  refine ⟨third.agree.pc.symm.trans edge,(reg _).trans (stack.trans sp),
    (reg _).trans (dest.trans h9),(reg _).trans n,(reg _).trans (a.trans h18),(reg _).trans f,
    (reg _).trans link,fun p h => (cells p (.inl h)).trans (bit.fixed first root second p h),?_,?_,?_⟩
  · intro p held ok
    have inside : (Access.read p .byte).Within (scope base s).protected := by
      intro i hi
      have z : i = 0 := by change i < 1 at hi; omega
      simpa [z] using held
    have pre : (Access.read p .byte).permitted s.mem = true := by
      simpa [Access.permitted, Width.bytes, Nat.mod_one] using ok
    have grant : mid.mem.canRead p 1 = true := by
      simpa [Access.permitted, Width.bytes, Nat.mod_one] using root.permission _ inside (first.permission _ inside pre)
    have input : (Access.read p .byte).permitted entry.mem = true := by
      simpa [Access.permitted, Width.bytes, Nat.mod_one] using
        (read_byte_of_cell (second.cell_eq root p held)).trans grant
    rw [read_byte_of_cell (cells p held)]
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using bit.permission _ inside input
  · intro p held ok
    have inside : (Access.write p .byte).Within (scope base s).protected := by
      intro i hi
      have z : i = 0 := by change i < 1 at hi; omega
      simpa [z] using held
    have pre : (Access.write p .byte).permitted s.mem = true := by
      simpa [Access.permitted, Width.bytes, Nat.mod_one] using ok
    have grant : mid.mem.canWrite p 1 = true := by
      simpa [Access.permitted, Width.bytes, Nat.mod_one] using root.permission _ inside (first.permission _ inside pre)
    have input : (Access.write p .byte).permitted entry.mem = true := by
      simpa [Access.permitted, Width.bytes, Nat.mod_one] using
        (write_byte_of_cell (second.cell_eq root p held)).trans grant
    rw [write_byte_of_cell (cells p held)]
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using bit.permission _ inside input
  · apply carry c.polyValid c.tableValid (data_ready first root second bit)
    exact fun p hit => cells p (.inr (.inr hit.symm))

end Crypto.Kzg.Interpolate.RISCV64
