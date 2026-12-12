import Proofs.KzgFrPow.RISCVControlPath
import Proofs.X25519Invert.RISCV64Public

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Kzg.FrInverse.RISCV64 (tablePrefix tableAddress table_read)
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.X25519.Invert.RISCV64 (Op observations projectAll public_fragment)

theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.cons_append, observations, ih, run]

private theorem table_observations (s : CPU) (i : Fin 256) (count : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    observations tablePrefix s =
      [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 2], [Access.fetch (s.pc + 6#64) 2],
       [Access.fetch (s.pc + 8#64) 4, Access.read (tableAddress s i.val) .double]] := by
  have shape : tablePrefix = tablePrefix.take 3 ++ tablePrefix.drop 3 := (List.take_append_drop 3 tablePrefix).symm
  conv_lhs => rw [shape, observations_append]
  let u := run (tablePrefix.take 3) s
  have address : u.reg 5#5 = tableAddress s i.val := (table_data_address s i count).1
  have next : u.pc = s.pc + 8#64 := by
    change s.pc + 4#64 + 2#64 + 2#64 = _
    simp only [BitVec.add_assoc]
    rfl
  have start : observations (tablePrefix.take 3) s =
      [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 2], [Access.fetch (s.pc + 6#64) 2]] := by
    change [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 2], [Access.fetch (s.pc + 4#64 + 2#64) 2]] = _
    rw [BitVec.add_assoc]
    rfl
  rw [start]
  change [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 2], [Access.fetch (s.pc + 6#64) 2]] ++
    [[Access.fetch u.pc 4, Access.read (u.reg 5#5 + 0#64) .double]] = _
  rw [next, address, BitVec.add_zero]
  rfl

private theorem TestSite.tail_observations (site : TestSite) (s : CPU) :
    observations [shiftLimb, maskLimb, site.branch] s =
      [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 4], [Access.fetch (s.pc + 8#64) 4]] := by
  cases site <;>
    change [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 4], [Access.fetch (s.pc + 4#64 + 4#64) 4]] = _ <;>
    rw [BitVec.add_assoc] <;> rfl

theorem TestSite.observations_public (site : TestSite) {s t : CPU}
    (pc : s.pc = t.pc) (pointer : s.reg 18#5 = t.reg 18#5)
    (i : Fin 256) (left : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (right : t.reg 19#5 = BitVec.ofNat 64 i.val) :
    observations (readExponent site) s = observations (readExponent site) t := by
  have first : observations tablePrefix s = observations tablePrefix t := by
    have addresses : tableAddress s i.val = tableAddress t i.val :=
      congrArg (· + BitVec.ofNat 64 (8 * (i.val / 64))) pointer
    rw [table_observations s i left, table_observations t i right, pc, addresses]
  have mid : (run tablePrefix s).pc = (run tablePrefix t).pc :=
    (table_read s i left).2.2.2.1.trans ((congrArg (· + 12#64) pc).trans (table_read t i right).2.2.2.1.symm)
  unfold readExponent
  rw [observations_append, observations_append, first, site.tail_observations, site.tail_observations, mid]

theorem TestSite.latch_observations (site : TestSite) (s : CPU) :
    observations site.latch s = [[Access.fetch s.pc 2], [Access.fetch (s.pc + 2#64) 4]] := by
  cases site <;> rfl

end Crypto.Kzg.FrPow.RISCV64
