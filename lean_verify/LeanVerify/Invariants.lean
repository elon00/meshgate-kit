import LeanVerify.Transitions
namespace LeanVerify
def meshgate_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= meshgate_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
