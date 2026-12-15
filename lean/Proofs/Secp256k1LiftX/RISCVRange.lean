import Proofs.Secp256k1LiftX.RISCVStart
import Proofs.Poly1305.RISCV64AeadGatePath

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 650000

open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.PointLoad (read_be_limbs_on)
open Crypto.P256.PointLoad.RISCV64 (comparisonWords modulusWordsAt)
open Crypto.Kzg.FrFromDigest (digestWords)

def parsed (s : CPU) := execute checkX (dispatch s)

theorem Invocation.dispatch_engine {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    Engine base s (dispatch s) initialSlots := by
  refine ⟨c.dispatched.regs,?_,?_⟩
  · rw [c.dispatched.memory]; exact c.saved_frame
  · intro slot val h; cases h

theorem Invocation.modulus_at {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    (modulusWordsAt (dispatch s)).value = prime := by
  have val := (c.constants c.dispatch_engine).modulus
  unfold modulusWordsAt
  rw [c.dispatched.regs.pool]
  exact val

theorem Invocation.coordinate_at {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    (digestWords (dispatch s).mem ((dispatch s).reg 18 + 1#64)).value = keyX s := by
  rw [c.dispatched.regs.input,c.dispatched.memory]
  exact congrArg Crypto.P256.ModAdd.Words.value
    (read_be_limbs_on c.input.extent c.saved_input 1 (by decide : 1 + 32 ≤ 33))

structure Parsed (base : BitVec 64) (s t : CPU) : Prop where
  engine : Engine base s t initialSlots
  status : t.reg 10 = 5#64
  value : (comparisonWords t).value = keyX s
  next : t.pc = base + (if keyX s < prime then 426#64 else 682#64)

theorem check_tag (s : CPU) : (execute checkX s).reg 19 = s.reg 19 :=
  Crypto.Poly1305.RISCV64.execute_keeps_register checkX s 19 (by decide +kernel)

theorem Invocation.parse {base : BitVec 64} {s : CPU} (c : Invocation base s)
    (site : (dispatch s).pc = base + 56#64) : Parsed base s (parsed s) := by
  have r := c.dispatched.regs
  have e := c.dispatch_engine
  have d := coordinate_effect (dispatch s)
  have tag := (check_tag (dispatch s)).trans r.tag
  unfold parsed
  refine ⟨⟨⟨d.stack.trans r.stack,d.input.trans r.input,d.output.trans r.output,d.pool.trans r.pool,tag⟩,
    by rw [d.memory]; exact e.frame,by rw [d.memory]; exact e.holds⟩,d.status,?_,?_⟩
  · rw [d.words]; exact c.coordinate_at
  · rw [d.pc,site,c.modulus_at,show BitVec.ofNat 64 1 = 1#64 from rfl,c.coordinate_at]
    split <;> rw [BitVec.add_assoc,BitVec.add_assoc] <;> rfl

end Crypto.Secp256k1.LiftX.RISCV64
