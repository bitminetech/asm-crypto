import Proofs.KzgEvaluate.ARMHitExit
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

def rewound (s : State) := runDecoded rewind s
def rewindEvents (s : State) := decodedEvents rewind s

structure Rewound (c : Context) (s t : State) (es : List (InstructionObservation)) : Prop where
  path : c.Path s es t
  stable : Outside c.frame.area (view s) (view t)
  after : AtIndex c t 0 (startPC .sub)

theorem rewind_checked (h : AtIndex c s 4096 rewindAt) :
    Rewound c s (rewound s) (rewindEvents s) := by
  have r := h.running
  have a := r.active.ready
  have l := a.layout
  have same : rewind = start := by decide +kernel
  have eq : rewound s = seeded s := by rw [rewound,seeded,same]
  have regs : Registers c.entry (rewound s) := by
    rw [eq,seeded,start_effect]
    obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := r.regs
    constructor <;> simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write] at a0 a1 a2 a3 a4 a5 a6 ⊢ <;> assumption
  have mem : (rewound s).mem = s.mem := by rw [eq,seeded,start_effect];rfl
  have live : (rewound s).status = .Running := by rw [eq,seeded,start_effect];exact r.live
  have path : c.Path s (rewindEvents s) (rewound s) := segment fragments.rewindOK h.pc a.code live
  refine ⟨path,fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem,
    ⟨⟨r.active.same path mem,regs,live,r.mulCode⟩,?_,?_⟩⟩
  · rw [eq,seeded,start_effect]
    change s.pc + 4#64 = _
    rw [h.pc,BitVec.add_assoc];rfl
  · rw [eq,seeded,start_effect]
    rfl

theorem rewind_pair (h : AtIndex c s 4096 rewindAt) (g : AtIndex d t 4096 rewindAt) (same : Public c d) :
    ∃ u v es, Rewound c s u es ∧ Rewound d t v es ∧ es.length ≤ 1 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have pub : rewindEvents s = rewindEvents t := by
    have sp : s.sp = t.sp := h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
    rw [rewindEvents,rewindEvents,rewind_bytes]
    simp [rewindOps,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execMoveWide,
      State.setPC,State.writeReg,State.writeReg64,State.advancePC,pc,sp]
  refine ⟨_,rewound t,_,rewind_checked h,?_,by change 1 ≤ 1;decide⟩
  rw [pub];exact rewind_checked g

end Crypto.Kzg.Evaluate.ARM64
