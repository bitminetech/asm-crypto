import Proofs.KzgVerifyCellKzgProofBatch.X86PowerGate

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsAggregate.X86_64 (parse_test)
open Crypto.Kzg.BatchImages.X86_64 (record rd)

def branch (s : Cpu) := checkedCount (checkedStatus s)

structure Gate (c : Context) (n : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + 805#64
  image : Installed c s
  success : s.regs.get .rax = 0
  count : (Rows.count s).toNat = n
  live : s.ms = none
  skip : canonical (c.base + 924#64) = true
  test : Grants c .status s
  read : Grants c .empty (checkedStatus s)

variable {c : Context} {s t : Cpu} {n : Nat}

theorem Gate.first (h : Gate c n s) :
    Arrays.Keep s (checkedStatus s) ∧ (checkedStatus s).mem = s.mem ∧
    (checkedStatus s).rip = c.base + 814#64 := by
  obtain ⟨keep,mem,pc⟩ := status_effect s h.live h.success
  exact ⟨keep,mem,by rw [pc,h.pc,BitVec.add_assoc];rfl⟩

theorem Gate.length (h : Gate c n s) :
    (Rows.count (checkedStatus s)).toNat = n := by
  simp only [Rows.count,h.first.2.1,h.first.1.1]
  exact h.count

theorem Gate.effect (h : Gate c n s) :
    Arrays.Keep s (branch s) ∧ (branch s).mem = s.mem ∧
    (branch s).rip = c.base + if n = 0 then 924#64 else 822#64 := by
  obtain ⟨keep,mem,pc⟩ := count_effect (checkedStatus s)
    (h.first.1.2.2.2.2.2.2.2.trans h.live) (by rw [h.first.2.2,BitVec.add_assoc];exact h.skip)
  refine ⟨h.first.1.trans keep,mem.trans h.first.2.1,?_⟩
  rw [branch,pc,h.first.2.2,BitVec.add_assoc,← h.length]
  have hz (v : BitVec 64) : v.toNat = 0 ↔ v = 0 :=
    ⟨fun a => BitVec.eq_of_toNat_eq a, fun a => by rw [a];rfl⟩
  simp only [hz]
  split <;> rfl

private theorem logStatus (s : Cpu) (live : s.ms = none) :
    Native.eventsFor (code .status) s = record s.rip (code .status) [[],[]] := by
  simp only [code,Native.eventsFor,record,parse_test _ live]
  rfl

private theorem logCount (s : Cpu) (live : s.ms = none) :
    Native.eventsFor (code .empty) s = record s.rip (code .empty) [[rd (s.regs.get .rsp + 112#64)],[]] := by
  simp (config := {decide := true}) [code,Native.eventsFor,record,Native.data,
    CellChallenge.X86_64.observes,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,rd,X86.step,Cpu.stopped,live,
    Cpu.setRip,Cpu.setFlags,fromReg,Ea.addr,Ea.offset,Size.bytes]

def events (s : Cpu) :=
  Native.eventsFor (code .status) s ++ Native.eventsFor (code .empty) (checkedStatus s)

theorem Gate.path (h : Gate c n s) : Path c s (events s) (branch s) := by
  have pre := replay (c := c) .status s h.pc h.image h.test
  have post := replay (c := c) .empty (checkedStatus s) h.first.2.2
    (Blocks.sameImage h.image h.first.2.1) h.read
  exact pre.append post

theorem Gate.paired (h : Gate c n s) (g : Gate c n t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ xs, Path c s xs (branch s) ∧ Path c t xs (branch t) ∧ xs.length = 4 := by
  have eq : events s = events t := by
    rw [events,events,logStatus _ h.live,logStatus _ g.live,
      logCount _ (h.first.1.2.2.2.2.2.2.2.trans h.live),
      logCount _ (g.first.1.2.2.2.2.2.2.2.trans g.live),
      h.first.2.2,g.first.2.2,h.first.1.1,g.first.1.1,h.pc,g.pc,sp]
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

#print axioms Gate.path
#print axioms Gate.paired
#print axioms Gate.length
#print axioms Gate.effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
