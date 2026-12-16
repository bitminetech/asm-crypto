import Proofs.KzgEvaluate.X86HitExit
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

def rewound (s : Cpu) := execute rewind s
def rewindEvents (s : Cpu) := parentTrace rewind s

structure Rewound (c : Context) (s t : Cpu) (es : List (Event)) : Prop where
  path : c.Path s es t
  stable : Outside c.frame.area (view s) (view t)
  after : AtIndex c t 0 (startPC .sub)

theorem rewind_checked (h : AtIndex c s 4096 rewindAt) :
    Rewound c s (rewound s) (rewindEvents s) := by
  have r := h.running
  have a := r.active.ready
  have l := a.layout
  have eq : rewound s = {s with rip := s.rip + 9#64, mem := s.mem.writeSize .q (counter s) 0} :=
    rewind_effect s r.live
  have live : (rewound s).ms = none := by rw [eq];exact r.live
  have path : c.Path s (rewindEvents s) (rewound s) := by
    refine Walk.main (fragment_replay (fragments c.adx).rewindOK h.pc a.code a.rights ?_ live)
    rw [rewind_bytes]
    refine ⟨⟨[⟨true,counter s,8⟩],?_,BatchInverse.X86_64.word_grant _ true _ r.write_counter⟩,trivial⟩
    simp [rewindOps,counter,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
  have mem : view (rewound s) = (view s).write64 (counter s) 0 := by
    rw [eq];exact Crypto.X86_64.byteView_write64 _ _ _
  have only : Outside (cell c.entry) (view s) (view (rewound s)) := by
    rw [mem,r.regs.counter_eq]
    exact tick_outside l _ _
  have g := space l
  have active := r.active.step path (Preserved.stack only g.inside g.saved)
  have regs : Registers c.entry (rewound s) := by
    rw [eq]
    obtain ⟨f,g,h,i,j,k,l⟩ := r.regs
    exact ⟨f,g,h,i,j,k,l⟩
  refine ⟨path,fun p hp => only p (mt (g.inside p) hp),
    ⟨⟨active,regs,live,r.mulCode,r.target,r.resume⟩,?_,tick_index r.regs regs 0 mem⟩⟩
  rw [eq]
  change s.rip + 9#64 = _
  rw [h.pc,BitVec.add_assoc];rfl

theorem rewind_pair (h : AtIndex c s 4096 rewindAt) (g : AtIndex d t 4096 rewindAt) (same : Public c d) :
    ∃ u v es, Rewound c s u es ∧ Rewound d t v es ∧ es.length ≤ 1 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  have pub : rewindEvents s = rewindEvents t := by
    have sp := h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
    change s.regs.get .rsp = t.regs.get .rsp at sp
    unfold rewindEvents
    rw [rewind_bytes]
    simp [rewindOps,parentTrace,Crypto.P256.PointMul.X86_64.observes,
      Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,
      Ea.addr,Ea.offset,Size.bytes,pc,sp]
  refine ⟨_,rewound t,_,rewind_checked h,?_,by rw [rewindEvents,rewind_bytes];exact le_rfl⟩
  rw [pub];exact rewind_checked g

end Crypto.Kzg.Evaluate.X86_64
