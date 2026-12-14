#import "@preview/shiroa:0.4.0": *

#show: book

#book-meta(
  title: "逻辑验证漫游指南",
  authors: ("Anne Baanen", "Alexander Bentkamp", "Jasmin Blanchette", "Johannes Hölzl", "Jannis Limperg"),
  repository: "https://github.com/Lean-zh/LoVe-zh",
  summary: [
    - #chapter("chapters/01-introduction.typ")[Introduction]
    - #chapter("chapters/02-chapter.typ")[逻辑验证漫游指南]
    - #chapter("chapters/03-chapter.typ")[前言]
    - #chapter("chapters/04-1.typ")[1\. 类型与项]
    - #chapter("chapters/05-2.typ")[2\. 程序与定理]
    - #chapter("chapters/06-3.typ")[3\. 逆向证明]
    - #chapter("chapters/07-4.typ")[4\. 正向证明]
    - #chapter("chapters/08-5.typ")[5\. 函数式编程]
    - #chapter("chapters/09-6.typ")[6\. 归纳谓词]
    - #chapter("chapters/10-7.typ")[7\. 带作用的编程]
    - #chapter("chapters/11-8.typ")[8\. 元编程]
    - #chapter("chapters/12-9.typ")[9\. 操作语义]
    - #chapter("chapters/13-10.typ")[10\. 霍尔逻辑]
    - #chapter("chapters/14-11.typ")[11\. 指称语义]
    - #chapter("chapters/15-12.typ")[12\. 数学的逻辑基础]
    - #chapter("chapters/16-13.typ")[13\. 基本数学结构]
    - #chapter("chapters/17-14.typ")[14\. 有理数与实数]
  ],
)

// re-export page template and helpers
#import "/templates/page.typ": project
#import "/templates/helpers.typ": lean-output, example-file, callout
#let book-page = project
#let cross-link = cross-link
