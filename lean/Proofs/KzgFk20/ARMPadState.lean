import Proofs.KzgFk20.ARMAxes
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

structure PadEntry (o : State) (c : Pad) : Prop where
  mem : o.mem = c.mem
  dest : o.readReg64 .x24 + o.readReg64 .x25 * 144#64 = c.dest
  src : o.pc + 6132#64 = c.src

structure PadKept (o s : State) : Prop where
  r0 : s.sp = o.sp
  r1 : s.status = o.status
  r2 : s.readReg64 .x19 = o.readReg64 .x19
  r3 : s.readReg64 .x20 = o.readReg64 .x20
  r4 : s.readReg64 .x21 = o.readReg64 .x21
  r5 : s.readReg64 .x22 = o.readReg64 .x22
  r6 : s.readReg64 .x23 = o.readReg64 .x23
  r7 : s.readReg64 .x24 = o.readReg64 .x24
  r8 : s.readReg64 .x25 = o.readReg64 .x25

theorem PadKept.trans (a : PadKept o s) (b : PadKept s t) : PadKept o t :=
  ⟨b.r0.trans a.r0,b.r1.trans a.r1,b.r2.trans a.r2,b.r3.trans a.r3,b.r4.trans a.r4,b.r5.trans a.r5,b.r6.trans a.r6,b.r7.trans a.r7,b.r8.trans a.r8⟩

structure AtWord (o : State) (c : Pad) (s : State) (i j off : Nat) : Prop where
  kept : PadKept o s
  mem : s.mem = c.after (i+j)
  pc : s.pc = o.pc + word off
  dest : s.readReg64 .x13 = c.dest
  src : i < 12 → s.readReg64 .x11 = c.source j
  dst : s.readReg64 .x12 = c.target (i+j)

theorem firstAxis_ready (h : PadEntry o c) :
    AtWord o c (runDecoded firstAxis o) 0 0 20 := by
  obtain ⟨x,y,d,pc,mem,r0,r1,r2,r3,r4,r5,r6,r7,r8⟩ := firstAxis_effect o
  refine ⟨⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩,?_,?_,?_,?_,?_⟩
  · rw [mem,h.mem];try rfl
  · rw [pc];try rfl
  · exact d.trans h.dest
  · intro _;rw [x];simpa [Pad.source,wordAt,word] using h.src
  · rw [y,h.dest];simp [Pad.target,wordAt]

theorem secondAxis_ready (h : PadEntry o c) (a : AtWord o c s 0 6 44) :
    AtWord o c (runDecoded secondAxis s) 6 0 56 := by
  obtain ⟨x,y,d,pc,mem,r0,r1,r2,r3,r4,r5,r6,r7,r8⟩ := secondAxis_effect s
  refine ⟨a.kept.trans ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩,?_,?_,?_,?_,?_⟩
  · rw [mem,a.mem];try rfl
  · rw [pc,a.pc,BitVec.add_assoc];try rfl
  · exact d.trans a.dest
  · intro _;rw [x,a.pc,BitVec.add_assoc];simpa [Pad.source,wordAt,word] using h.src
  · rw [y,a.dest];simp [Pad.target,wordAt]

theorem lastAxis_ready (h : PadEntry o c) (a : AtWord o c s 6 6 80) :
    AtWord o c (runDecoded lastAxis s) 12 0 84 := by
  obtain ⟨x,y,d,pc,mem,r0,r1,r2,r3,r4,r5,r6,r7,r8⟩ := lastAxis_effect s
  refine ⟨a.kept.trans ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8⟩,?_,?_,?_,?_,?_⟩
  · rw [mem,a.mem];try rfl
  · rw [pc,a.pc,BitVec.add_assoc];try rfl
  · exact d.trans a.dest
  · intro bad;omega
  · rw [y,a.dest];simp [Pad.target,wordAt]

end Crypto.Kzg.Fk20.ARM64
