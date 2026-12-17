import Proofs.KzgFk20.X86Axes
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

structure PadEntry (o : Cpu) (c : Pad) : Prop where
  mem : (byteView o.mem) = c.mem
  dest : o.regs.get .r12 + o.regs.get .r15 * 144#64 + 524288#64 = c.dest
  src : o.rip + 5560#64 = c.src
  live : o.ms = none

structure PadKept (o s : Cpu) : Prop where
  r0 : s.regs.get .rsp = o.regs.get .rsp
  r1 : s.regs.get .rbx = o.regs.get .rbx
  r2 : s.regs.get .rbp = o.regs.get .rbp
  r3 : s.regs.get .r12 = o.regs.get .r12
  r4 : s.regs.get .r13 = o.regs.get .r13
  r5 : s.regs.get .r14 = o.regs.get .r14
  r6 : s.regs.get .r15 = o.regs.get .r15
  live : s.ms = none

theorem PadKept.trans (a : PadKept o s) (b : PadKept s t) : PadKept o t :=
  ⟨b.r0.trans a.r0,b.r1.trans a.r1,b.r2.trans a.r2,b.r3.trans a.r3,b.r4.trans a.r4,b.r5.trans a.r5,b.r6.trans a.r6,b.live⟩

structure AtWord (o : Cpu) (c : Pad) (s : Cpu) (i j off : Nat) : Prop where
  kept : PadKept o s
  mem : (byteView s.mem) = c.after (i+j)
  pc : s.rip = o.rip + word off
  dest : s.regs.get .rsi = c.dest
  src : i < 12 → s.regs.get .rcx = c.src
  dst : i < 12 → s.regs.get .rdx = c.target i
  zero : i = 12 → s.regs.get .rax = 0#64
  clear : i = 12 → s.regs.get .rcx = c.target (i+j)

theorem firstAxis_ready (h : PadEntry o c) :
    AtWord o c (execute firstAxis o) 0 0 25 := by
  obtain ⟨x,d,y,pc,mem,r0,ok,r1,r2,r3,r4,r5,r6⟩ := firstAxis_effect o h.live
  refine ⟨⟨r0,r1,r2,r3,r4,r5,r6,ok⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mem,h.mem];try rfl
  · rw [pc];try rfl
  · exact d.trans h.dest
  · intro _;rw [x];simpa [Pad.source,wordAt,word] using h.src
  · intro _;rw [y,h.dest];simp [Pad.target,wordAt]
  · intro bad;omega
  · intro bad;omega

theorem secondAxis_ready (h : PadEntry o c) (a : AtWord o c s 0 6 71) :
    AtWord o c (execute secondAxis s) 6 0 82 := by
  obtain ⟨x,d,y,pc,mem,r0,ok,r1,r2,r3,r4,r5,r6⟩ := secondAxis_effect s a.kept.live
  refine ⟨a.kept.trans ⟨r0,r1,r2,r3,r4,r5,r6,ok⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mem,a.mem];try rfl
  · rw [pc,a.pc,BitVec.add_assoc];try rfl
  · exact d.trans a.dest
  · intro _;rw [x,a.pc,BitVec.add_assoc];simpa [Pad.source,wordAt,word] using h.src
  · intro _;rw [y,a.dest];simp [Pad.target,wordAt]
  · intro bad;omega
  · intro bad;omega

theorem lastAxis_ready (h : PadEntry o c) (a : AtWord o c s 6 6 128) :
    AtWord o c (execute lastAxis s) 12 0 134 := by
  obtain ⟨x,d,y,pc,mem,r0,ok,r1,r2,r3,r4,r5,r6⟩ := lastAxis_effect s a.kept.live
  refine ⟨a.kept.trans ⟨r0,r1,r2,r3,r4,r5,r6,ok⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mem,a.mem];try rfl
  · rw [pc,a.pc,BitVec.add_assoc];try rfl
  · exact d.trans a.dest
  · intro bad;omega
  · intro bad;omega
  · exact fun _ => y
  · intro _;rw [x,a.dest];rfl

end Crypto.Kzg.Fk20.X86_64
