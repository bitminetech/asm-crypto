import Proofs.Secp256k1LiftX.X86Parity

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (dataEvents localAccesses data_grants_of_events)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X25519.Invert.X86_64 (testLowBit)

def parityTrace (u : Cpu) := parentTrace parityCode u

theorem parity_data (s : Cpu) :
    dataEvents parityCode s = some [⟨false,s.regs.get .rsp + 96#64,8⟩] := by
  have read : localAccesses s loadLow = some [⟨false,s.regs.get .rsp + 96#64,8⟩] := by
    simp [loadLow,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,fromReg]
  have x (t : Cpu) : localAccesses t xorTag = some [] := rfl
  have b (t : Cpu) : localAccesses t testLowBit = some [] := rfl
  have j (t : Cpu) : localAccesses t skipNegate = some [] := rfl
  simp only [parityCode,dataEvents,read,x,b,j]
  rfl

def matchesTag (s : Cpu) := matching (UInt8.ofBitVec (keyTag s)) (yOrdinary (keyX s))

theorem Engine.keep_eq {base : BitVec 64} {s u : Cpu} (e : Engine base s u (throughParity (keyX s))) :
    keep u = matchesTag s := by
  have temp := (e.holds .temporary (yOrdinary (keyX s)) rfl).1
  unfold matchesTag
  rw [← temp,← sameParity_word,keep,byteView_read64,e.regs.stack,e.regs.tag]
  rfl

attribute [local irreducible] parityCode

theorem Invocation.parity_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace}
    (path : LinkedReplay (family base) a s trace u)
    (e : Engine base s u (throughParity (keyX s)))
    (site : u.rip = base + 441#64) :
    let v := execute parityCode u
    LinkedReplay (family base) a u (parityTrace u) v ∧ Engine base s v (throughParity (keyX s)) ∧
      v.rip = base + (if matchesTag s then 526#64 else 453#64) := by
  have canon : canonical (u.rip + 85#64) = true := by
    rw [site,BitVec.add_assoc]
    exact c.canonical_site 526 (by decide +kernel)
  have done := parity_result u e.regs.live canon
  have grants : Crypto.Poly1305.X86_64.DataGrants a parityCode u := by
    apply data_grants_of_events (parity_data u)
    intro event member
    obtain rfl := List.mem_singleton.mp member
    exact c.local_read e.regs.stack 96 (by decide)
  refine ⟨c.block path parity_checked site grants done.live,?_,?_⟩
  · exact ⟨⟨done.stack.trans e.regs.stack,done.input.trans e.regs.input,done.output.trans e.regs.output,
      done.pool.trans e.regs.pool,done.tag.trans e.regs.tag,done.live⟩,
      by rw [done.memory]; exact e.frame,by rw [done.memory]; exact e.holds⟩
  · rw [done.pc,site,e.keep_eq,BitVec.add_assoc]
    split <;> rfl

end Crypto.Secp256k1.LiftX.X86_64
